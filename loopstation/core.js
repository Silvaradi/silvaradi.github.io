/*
 * Loopstation · Audio-Kern
 * ---------------------------------------------------------------------------
 * Läuft als AudioWorklet im Audio-Thread (Fallback: ScriptProcessor im Hauptthread).
 * Enthält außerdem reine Hilfsfunktionen (Limiter, Kalibrier-Analyse, Mixdown,
 * WAV-Export), die auch im Hauptthread genutzt werden.
 *
 * Zeitachse
 *   Alle Positionen sind Sample-Frames des AudioContext. Ein Ausgabesample, das bei
 *   Frame X berechnet wird, gehört zur Zeitachsen-Position X. Ein Eingangssample, das
 *   bei Frame P eintrifft, wurde gespielt, als Position P − rtl zu hören war
 *   (rtl = Roundtrip-Latenz). Deshalb landen Aufnahmen genau dort, wo man sie hört.
 *
 * Schichten
 *   Der Loop besteht aus Schichten: die erste Aufnahme und jeder Overdub sind eigene
 *   Puffer gleicher Länge. Rückgängig/Wiederherstellen verschiebt nur eine Schicht
 *   (sofort, mit kurzer Blende). Jede Schicht lässt sich einzeln stumm schalten und in
 *   der Lautstärke regeln (weich, ohne Knacken; gilt auch für den Export).
 *
 * Echo herausrechnen
 *   Ohne Kopfhörer nimmt das Mikrofon die laufenden Schichten mit auf. Zu jeder neuen Aufnahme
 *   wird deshalb das tatsächlich abgespielte Signal mitgeschrieben. Nach der Aufnahme schätzt der
 *   Hauptthread daraus den Weg Lautsprecher → Raum → Mikrofon und zieht das Echo ab (echoSteps).
 *
 * Equalizer
 *   Jede Schicht hat einen eigenen 4-Band-EQ, dazu kommt ein Master-EQ auf die Summe (vor Limiter, Messtönen und
 *   Mithören). Die Aufnahmen selbst bleiben unverändert; der EQ wirkt beim Abspielen und beim Export (EqProc).
 *
 * Schichtlänge
 *   Ein Overdub ist höchstens eine Runde lang: Er endet automatisch ('stop'), oder jede weitere
 *   Runde ersetzt die vorige ('replace'; die Schicht ist währenddessen stumm).
 *
 * Loop an/aus, Position
 *   Mit Loop wiederholt sich die Aufnahme endlos (wie bisher). Ohne Loop läuft die Wiedergabe von der
 *   Position bis zum Ende (kurz ausgeblendet, danach Stille), hält dort an und springt auf den Anfang;
 *   eine neue Schicht endet spätestens am Ende. Pause merkt sich die Position (pos), Stopp setzt sie auf den
 *   Anfang. „Aufnehmen“ im Stand startet die Wiedergabe mit. Sprünge während der Wiedergabe blenden kurz aus,
 *   setzen den Ursprung neu und blenden wieder ein (kein Knacken).
 *
 * Audiodatei laden
 *   Eine im Hauptthread dekodierte Datei (mono, Abtastrate des AudioContext) wird als Schicht übernommen:
 *   ohne Inhalt als erste Schicht (legt die Länge fest), sonst als weitere Schicht gleicher Länge.
 *
 * Start beim ersten Ton
 *   Mit Loop wartet eine Aufnahme nach dem Tippen auf neuen Klang (ohne Loop beginnt sie sofort beim Tippen). Die Klangerkennung (Detect) vergleicht
 *   Eingang und Wiedergabe zeitgleich und unterscheidet so eigenes Spiel vom Lautsprecher-Echo.
 *
 * Echtzeit-Regel
 *   Nichts im Audio-Thread darf lange blockieren. Große Kopien laufen nativ (TypedArray.set)
 *   und portionsweise pro Audio-Block (Aufnahme einsetzen, Zusammenführen, Wellenform, Export).
 *
 * Datenschutz: Dieser Code hat keinerlei Netzwerkzugriff. Audio existiert nur im Speicher.
 */
(function (G) {
  'use strict';

  const CB = 16;                      // Blockgröße für wachsende Speicher: 65536 Samples
  const CH = 1 << CB;
  const CM = CH - 1;
  const BINS = 200;                   // Auflösung der Wellenform-Vorschau
  const NT = 1;                       // ein Loop mit seinen Schichten
  const VMAX = 2.25;                  // höchste Schicht-Lautstärke (Regler 150 % → +7 dB)
  const CEIL = Math.pow(10, -1 / 20); // −1 dBFS
  const JOB_PEAKS = 16384;            // Samples pro Audio-Block für die Wellenform
  const JOB_COPY = 65536;             // Samples pro Audio-Block für Kopien
  const JOB_MERGE = 32768;            // Samples pro Audio-Block beim Zusammenführen
  const GUARD = 0.2;                  // s: Tippgeräusch direkt nach dem Antippen ignorieren
  const PRE = 0.03;                   // s: Vorlauf vor dem erkannten Einsatz (Anschlag bleibt erhalten)
  const K_ECHO = 4;                   // neuer Klang: 6 dB über dem erwarteten Echo (Rauschabstand
                                      // und Mindestpegel je nach Empfindlichkeit, siehe setSens)
  const K_RES = 32;                   // dasselbe für den Rest nach der Echo-Vorhersage: 15 dB Abstand – der Rest
                                      // schwankt mit dem Inhalt des Loops stärker als das Echo selbst
  const C_DEF = 0.25;                 // Kopplung Lautsprecher → Mikrofon, solange nichts gelernt ist
  const R_MIN = 1e-5;                 // Wiedergabe-Energie, ab der sich die Kopplung lernen lässt

  const mod = (a, n) => { const r = a % n; return r < 0 ? r + n : r; };
  const TRAIN_S = 12;                 // s: Trainingsfenster der Echo-Schätzung je Abschnitt (die jüngsten)

  /** Weiche Begrenzung oberhalb von −1 dBFS (nur für den Eingang). */
  function softClip(s) {
    const a = s < 0 ? -s : s;
    if (a <= CEIL) return s;
    const y = CEIL + (1 - CEIL) * Math.tanh((a - CEIL) / (1 - CEIL));
    return s < 0 ? -y : y;
  }

  /** Wachsender Sample-Speicher in festen Blöcken (kein großes Umkopieren im Audio-Thread). */
  class Tape {
    constructor() { this.c = []; this.n = 0; }
    push(v) {
      const k = this.n >> CB;
      if (k === this.c.length) this.c.push(new Float32Array(CH));
      this.c[k][this.n & CM] = v;
      this.n++;
    }
    get(i) { return this.c[i >> CB][i & CM]; }
    /** Kopiert n Samples ab Index from nativ nach dst[off …]. */
    copyTo(from, n, dst, off) {
      while (n > 0) {
        const ci = from & CM, m = Math.min(n, CH - ci);
        dst.set(this.c[from >> CB].subarray(ci, ci + m), off);
        from += m; off += m; n -= m;
      }
    }
  }

  /**
   * Brickwall-Limiter mit 2 ms Lookahead.
   * Gleitendes Minimum der Zielverstärkung + Kastenmittel über das Lookahead-Fenster
   * garantieren, dass kein Sample die Decke (−1 dBFS) überschreitet.
   */
  class Limiter {
    constructor(sr) {
      const D = Math.max(1, Math.round(sr * 0.002));
      const W = D + 1;
      this.D = D; this.W = W;
      this.rel = 1 - Math.exp(-1 / (sr * 0.12));
      this.dl = new Float32Array(D); this.di = 0;
      this.qv = new Float64Array(W); this.qn = new Float64Array(W);
      this.qh = 0; this.qt = 0; this.qc = 0;
      this.bx = new Float64Array(W).fill(1); this.bi = 0; this.bs = W;
      this.r = 1; this.n = 0; this.gmin = 1;
    }
    run(x) {
      const W = this.W;
      const a = x < 0 ? -x : x;
      const t = a > CEIL ? CEIL / a : 1;
      const n = this.n++;
      while (this.qc > 0 && this.qn[this.qh] <= n - W) { this.qh = this.qh === W - 1 ? 0 : this.qh + 1; this.qc--; }
      while (this.qc > 0) {
        const b = this.qt === 0 ? W - 1 : this.qt - 1;
        if (this.qv[b] >= t) { this.qt = b; this.qc--; } else break;
      }
      this.qv[this.qt] = t; this.qn[this.qt] = n;
      this.qt = this.qt === W - 1 ? 0 : this.qt + 1; this.qc++;
      const m = this.qv[this.qh];
      this.r = m < this.r ? m : this.r + (m - this.r) * this.rel;
      this.bs += this.r - this.bx[this.bi]; this.bx[this.bi] = this.r;
      this.bi = this.bi === W - 1 ? 0 : this.bi + 1;
      let g = this.bs / W;
      if (g > 1) g = 1;
      if (g < this.gmin) this.gmin = g;
      const y = this.dl[this.di];
      this.dl[this.di] = x;
      this.di = this.di === this.D - 1 ? 0 : this.di + 1;
      return y * g;
    }
  }

  // ───────────────────────── Equalizer: 4 Bänder je Schicht und für den Master ─────────────────────────
  // Zustandsvariablen-Filter nach Andrew Simper (Cytomic, „linear trapezoidal SVF“): bleibt auch beim Ziehen eines
  // Bands stabil und ohne Klicks. Alle Typen teilen dieselbe Struktur, nur die Integratorverstärkung g, die Dämpfung k
  // und die Ausgangsgewichte m0…m2 unterscheiden sich. Die Anzeige rechnet mit denselben Koeffizienten (eqResponse).
  // Parameter: { on, b: [[Typ, Frequenz (Hz), Verstärkung (dB), Güte Q] × 4] }.
  const EQ_N = 4;
  const EQ_FMIN = 20, EQ_FMAX = 20000;                  // Hz
  const EQ_GMAX = 15;                                   // dB: Bereich ±15
  const EQ_QMIN = 0.3, EQ_QMAX = 10, EQ_QMAX_SH = 2;    // Güte: Glocke bis 10, Kuhschwanz und Sperren bis 2
  // Typen je Band: 1 Tiefen-Kuhschwanz oder Low-Cut, 2–3 Glocke, 4 Höhen-Kuhschwanz oder High-Cut. Der erste ist die Vorgabe.
  const EQ_TYPES = [['ls', 'hp'], ['pk'], ['pk'], ['hs', 'lp']];
  // Vorgabe = die vier Bereiche der Oberfläche (Bass, Wärme, Mitten, Höhen): gleichmäßig auf der log. Achse 20 Hz – 20 kHz
  // (Mitten bei 47 Hz, 267 Hz, 1,5 kHz, 8,4 kHz; je 2,5 Oktaven). Glocken breit (Q 0,7) und glatt überlagernd,
  // Kuhschwänze eine Oktave nach innen: Sie wirken in der Mitte ihres Bereichs schon fast voll.
  const EQ_DEF = [['ls', 95, 0, 0.71], ['pk', 267, 0, 0.7], ['pk', 1500, 0, 0.7], ['hs', 4200, 0, 0.71]];
  const eqCut = (ty) => ty === 'hp' || ty === 'lp';        // Sperren wirken immer; die übrigen Typen nur mit Verstärkung ≠ 0
  const eqQMax = (ty) => (ty === 'pk' ? EQ_QMAX : EQ_QMAX_SH);

  /** Neutrale Vorgabe (an, alle Bänder 0 dB). */
  function eqDefault() { return { on: true, b: EQ_DEF.map((d) => d.slice()) }; }

  /** Beliebige Eingabe → gültige Parameter (Typen je Band, Bereiche). Fehlendes wird zur Vorgabe. */
  function eqSanitize(v) {
    const out = eqDefault();
    if (!v || typeof v !== 'object') return out;
    out.on = v.on !== false;
    const src = Array.isArray(v.b) ? v.b : [];
    for (let i = 0; i < EQ_N; i++) {
      const s = src[i], d = out.b[i];
      if (!Array.isArray(s)) continue;
      const ty = EQ_TYPES[i].indexOf(s[0]) >= 0 ? s[0] : d[0];
      const f = +s[1], g = +s[2], q = +s[3];
      d[0] = ty;
      if (Number.isFinite(f)) d[1] = Math.min(EQ_FMAX, Math.max(EQ_FMIN, f));
      if (Number.isFinite(g)) d[2] = Math.min(EQ_GMAX, Math.max(-EQ_GMAX, g));
      d[3] = Math.min(eqQMax(ty), Math.max(EQ_QMIN, Number.isFinite(q) ? q : d[3]));
    }
    return out;
  }

  /** Klingt der EQ neutral (aus, oder kein Band wirkt)? */
  function eqFlat(p) {
    if (!p || !p.on) return true;
    for (let i = 0; i < EQ_N; i++) { const b = p.b[i]; if (eqCut(b[0]) || b[2] !== 0) return false; }
    return true;
  }

  /** Klingen zwei EQs gleich? (Beide neutral oder in allen wirksamen Werten gleich.) */
  function eqSame(a, b) {
    const fa = eqFlat(a), fb = eqFlat(b);
    if (fa || fb) return fa && fb;
    for (let i = 0; i < EQ_N; i++) {
      const x = a.b[i], y = b.b[i];
      if (x[0] !== y[0] || x[2] !== y[2]) return false;
      if ((eqCut(x[0]) || x[2] !== 0) && (x[1] !== y[1] || x[3] !== y[3])) return false;
    }
    return true;
  }

  /** Koeffizienten eines Bands nach c: [a1, a2, a3, m0, m1, m2, g, k]. */
  function svfCoefs(ty, f, dB, q, sr, c) {
    const A = Math.pow(10, dB / 40);
    let g = Math.tan((Math.PI * Math.min(f, 0.45 * sr)) / sr), k = 1 / q, m0 = 1, m1 = 0, m2 = 0;
    switch (ty) {
      case 'pk': k = 1 / (q * A); m1 = k * (A * A - 1); break;
      case 'ls': g /= Math.sqrt(A); m1 = k * (A - 1); m2 = A * A - 1; break;
      case 'hs': g *= Math.sqrt(A); m0 = A * A; m1 = k * (1 - A) * A; m2 = 1 - A * A; break;
      case 'hp': m1 = -k; m2 = -1; break;
      case 'lp': m0 = 0; m2 = 1; break;
    }
    const a1 = 1 / (1 + g * (g + k)), a2 = g * a1;
    c[0] = a1; c[1] = a2; c[2] = g * a2; c[3] = m0; c[4] = m1; c[5] = m2; c[6] = g; c[7] = k;
    return c;
  }

  /**
   * Betragsgang in dB an den Frequenzen fr – ganzer EQ oder nur Band bi. Exakt für das digitale Filter: Die
   * Trapez-Integration bildet die analoge Frequenz Ω = tan(π f / sr) / g ab, H(s) = (m0 (s² + k s + 1) + m1 s + m2) / (s² + k s + 1).
   */
  function eqResponse(p, fr, sr, out, bi) {
    const c = new Float64Array(8), n = fr.length;
    if (!out) out = new Float64Array(n);
    out.fill(0);
    if (!p || !p.on) return out;
    for (let i = 0; i < EQ_N; i++) {
      if (bi != null && i !== bi) continue;
      const b = p.b[i];
      if (!eqCut(b[0]) && b[2] === 0) continue;
      svfCoefs(b[0], b[1], b[2], b[3], sr, c);
      const g = c[6], k = c[7], m0 = c[3], m1 = c[4], m2 = c[5];
      for (let j = 0; j < n; j++) {
        const W = Math.tan((Math.PI * Math.min(fr[j], 0.4999 * sr)) / sr) / g;
        const dr = 1 - W * W, di = k * W, nr = m0 * dr + m2, ni = (m0 * k + m1) * W;
        const q2 = (nr * nr + ni * ni) / (dr * dr + di * di);
        out[j] += 10 * Math.log10(q2 > 1e-30 ? q2 : 1e-30);
      }
    }
    return out;
  }

  /**
   * Equalizer für einen Signalweg in Echtzeit. set(p) setzt Zielwerte, process(x, n) filtert in place (Bänder in Reihe).
   * Frequenz, Verstärkung und Güte gleiten in ~20 ms zum Ziel (Koeffizienten alle 32 Samples neu, nur solange sich
   * etwas bewegt). Typwechsel und An/Aus blenden den Anteil des Bands kurz aus (w → 0), schalten um und blenden wieder
   * ein. Ein Band bei genau 0 dB (oder ausgeblendet) wird übersprungen; wirkt es wieder, beginnt sein Zustand bei null –
   * unhörbar, weil sein Anteil dann noch fast null ist. idle: Nichts wirkt, process kehrt sofort zurück.
   * Keine Speicheranforderungen in process (Echtzeit).
   */
  class EqProc {
    constructor(sr) {
      this.sr = sr;
      this.SB = 32;
      this.al = 1 - Math.exp(-this.SB / (0.02 * sr));      // Gleiten (~20 ms)
      this.aw = 1 - Math.exp(-this.SB / (0.008 * sr));     // Aus-/Einblenden (~8 ms)
      this.c = new Float64Array(8);
      this.B = EQ_DEF.map((d) => ({
        ty: d[0], lf: Math.log(d[1]), g: d[2], lq: Math.log(d[3]), w: 1,       // aktuell
        tty: d[0], tlf: Math.log(d[1]), tg: d[2], tlq: Math.log(d[3]), tw: 1,  // Ziel
        s1: 0, s2: 0, a1: 0, a2: 0, a3: 0, c0: 1, c1: 0, c2: 0, live: false, dirty: false,
      }));
      this.idle = true;
    }

    /** Neue Zielwerte (bereinigt). jump: sofort übernehmen (Export, oder wenn gerade nichts klingt). */
    set(p, jump) {
      for (let i = 0; i < EQ_N; i++) {
        const b = this.B[i], v = p.b[i];
        b.tty = v[0]; b.tlf = Math.log(v[1]); b.tg = v[2]; b.tlq = Math.log(v[3]); b.tw = p.on ? 1 : 0;
        b.dirty = true;
      }
      if (jump) this.settle(); else this.idle = false;
    }

    /** Zustand nullen, Werte aufs Ziel: wenn nichts (mehr) klingt, z. B. bei gestopptem Loop. */
    settle() {
      let busy = false;
      for (let i = 0; i < EQ_N; i++) {
        const b = this.B[i];
        b.s1 = 0; b.s2 = 0; b.ty = b.tty; b.lf = b.tlf; b.g = b.tg; b.lq = b.tlq; b.w = b.tw; b.live = false; b.dirty = true;
        if (b.w > 0 && (eqCut(b.ty) || b.g !== 0)) busy = true;
      }
      this.idle = !busy;
    }

    /** Alle Werte am Ziel (nichts gleitet)? Nur dann haben zwei gleiche EQs dieselben Koeffizienten. */
    steady() {
      if (this.idle) return true;                     // untätig: Werte am Ziel und neutral
      for (let i = 0; i < EQ_N; i++) if (this.B[i].dirty) return false;
      return true;
    }

    /** Nachklang eines gleichen, eingeschwungenen EQs übernehmen (linear: Zustände addieren sich). */
    absorb(o) {
      for (let i = 0; i < EQ_N; i++) {
        const b = this.B[i], q = o.B[i];
        if (q.live) { b.s1 += q.s1; b.s2 += q.s2; }
      }
    }

    /** Klingt nichts mehr nach? */
    quiet() {
      for (let i = 0; i < EQ_N; i++) {
        const b = this.B[i];
        if (b.live && (b.s1 > 1e-10 || b.s1 < -1e-10 || b.s2 > 1e-10 || b.s2 < -1e-10)) return false;
      }
      return true;
    }

    /** Ein Unterblock: Werte zum Ziel führen, Koeffizienten neu, Aktivität bestimmen. */
    glide(b) {
      // Wirkt das Band gerade nicht, springen Frequenz und Güte aufs Ziel (unhörbar) – nur die Verstärkung gleitet.
      // Sonst glitte ein neu eingeschaltetes Band hörbar von seiner alten Frequenz her.
      if (!b.live && b.ty === b.tty) { b.lf = b.tlf; b.lq = b.tlq; }
      const wt = b.ty === b.tty ? b.tw : 0;                 // Typwechsel: erst ausblenden
      let w = b.w + (wt - b.w) * this.aw;
      if (w - wt < 1e-3 && wt - w < 1e-3) w = wt;
      b.w = w;
      if (b.ty !== b.tty && w === 0) { b.ty = b.tty; b.lf = b.tlf; b.g = b.tg; b.lq = b.tlq; b.s1 = 0; b.s2 = 0; }
      const al = this.al;
      let lf = b.lf + (b.tlf - b.lf) * al, g = b.g + (b.tg - b.g) * al, lq = b.lq + (b.tlq - b.lq) * al;
      if (lf - b.tlf < 1e-4 && b.tlf - lf < 1e-4) lf = b.tlf;
      if (g - b.tg < 1e-3 && b.tg - g < 1e-3) g = b.tg;
      if (lq - b.tlq < 1e-4 && b.tlq - lq < 1e-4) lq = b.tlq;
      b.lf = lf; b.g = g; b.lq = lq;
      const live = w > 0 && (eqCut(b.ty) || g !== 0);
      if (live && !b.live) { b.s1 = 0; b.s2 = 0; }
      b.live = live;
      if (live) {
        const c = svfCoefs(b.ty, Math.exp(lf), g, Math.exp(lq), this.sr, this.c);
        b.a1 = c[0]; b.a2 = c[1]; b.a3 = c[2];
        b.c0 = 1 + w * (c[3] - 1); b.c1 = w * c[4]; b.c2 = w * c[5];
      }
      b.dirty = !(b.ty === b.tty && w === b.tw && lf === b.tlf && g === b.tg && lq === b.tlq);
    }

    process(x, n) {
      if (this.idle) return;
      const B = this.B, SB = this.SB;
      for (let o = 0; o < n; o += SB) {
        const e = o + SB < n ? o + SB : n;
        for (let i = 0; i < EQ_N; i++) {
          const b = B[i];
          // Ausgangsgewichte vorher (übersprungenes Band = durchlässig): Sie gleiten im Unterblock je Sample zum neuen
          // Wert – sonst ergäben An/Aus, Voreinstellungen und Typwechsel eine Treppe alle 32 Samples (Knistern).
          const p0 = b.live ? b.c0 : 1, p1 = b.live ? b.c1 : 0, p2 = b.live ? b.c2 : 0;
          if (b.dirty) this.glide(b);
          if (!b.live) continue;
          const a1 = b.a1, a2 = b.a2, a3 = b.a3;
          let s1 = b.s1, s2 = b.s2;
          if (p0 === b.c0 && p1 === b.c1 && p2 === b.c2) {
            const c0 = b.c0, c1 = b.c1, c2 = b.c2;
            for (let j = o; j < e; j++) {
              const v0 = x[j], v3 = v0 - s2;
              const v1 = a1 * s1 + a2 * v3, v2 = s2 + a2 * s1 + a3 * v3;
              s1 = 2 * v1 - s1; s2 = 2 * v2 - s2;
              x[j] = c0 * v0 + c1 * v1 + c2 * v2;
            }
          } else {
            const L = e - o, d0 = (b.c0 - p0) / L, d1 = (b.c1 - p1) / L, d2 = (b.c2 - p2) / L;
            let c0 = p0, c1 = p1, c2 = p2;
            for (let j = o; j < e; j++) {
              c0 += d0; c1 += d1; c2 += d2;
              const v0 = x[j], v3 = v0 - s2;
              const v1 = a1 * s1 + a2 * v3, v2 = s2 + a2 * s1 + a3 * v3;
              s1 = 2 * v1 - s1; s2 = 2 * v2 - s2;
              x[j] = c0 * v0 + c1 * v1 + c2 * v2;
            }
          }
          b.s1 = s1; b.s2 = s2;
        }
      }
      let busy = false;
      for (let i = 0; i < EQ_N; i++) {
        const b = B[i];
        if (b.live) {
          busy = true;
          if (b.s1 < 1e-25 && b.s1 > -1e-25) b.s1 = 0;    // keine Denormals beim Ausklingen
          if (b.s2 < 1e-25 && b.s2 > -1e-25) b.s2 = 0;
        } else if (b.dirty) busy = true;
      }
      this.idle = !busy;
    }
  }

  /**
   * Klangerkennung: unterscheidet neuen Klang vom Echo der Wiedergabe.
   * Eingang und Wiedergabe werden derselben Zeitachsen-Position zugeordnet, hochpassgefiltert
   * und in Blöcken von ~4 ms verglichen. Gelernt werden der Rauschboden und die Kopplung
   * Lautsprecher → Mikrofon – nur solange nichts aufgenommen wird.
   */
  class Detect {
    constructor(sr) {
      const B = Math.max(32, Math.round(sr * 0.004)), bs = B / sr;
      this.B = B;
      // Hochpass 400 Hz (Butterworth): Handy-Lautsprecher geben darunter kaum etwas wieder
      const w = (2 * Math.PI * 400) / sr, cw = Math.cos(w), al = Math.sin(w) / Math.SQRT2, a0 = 1 + al;
      this.b0 = (1 + cw) / 2 / a0; this.b1 = -(1 + cw) / a0; this.a1 = (-2 * cw) / a0; this.a2 = (1 - al) / a0;
      this.s1 = 0; this.s2 = 0; this.u1 = 0; this.u2 = 0;
      this.k = 0; this.ei = 0; this.er = 0;
      // Erwartetes Echo: Spitzen der Wiedergabe ±40 ms halten (±8 ms, wenn die Verzögerung bekannt ist),
      // dann schnell abklingen (−30 dB/100 ms); dazu ein leiser Nachhall (−10 dB, −10 dB/100 ms).
      this.hold = new Float32Array(Math.ceil(0.08 / bs) + 1); this.hi = 0;
      this.winLong = this.hold.length;                 // Verzögerung unbekannt: ±40 ms
      this.winShort = Math.ceil(0.016 / bs) + 1;       // Verzögerung gemessen: ±8 ms
      this.win = this.winLong;
      this.decF = Math.pow(10, -30 * bs); this.dec = Math.pow(10, -10 * bs);
      this.ef = 0; this.es = 0;
      this.decS = Math.pow(10, -0.5 * bs);         // Spitzenwert der Wiedergabe: −10 dB pro 2 s
      this.renv = 0; this.rmax = 0;
      let NB = 64;
      while (NB < (4 * sr) / B) NB <<= 1;          // Blockverlauf der letzten ~4 s
      this.NB = NB;
      this.bx = new Float64Array(NB); this.bE = new Float32Array(NB); this.bR = new Float32Array(NB); this.bN = new Float32Array(NB);
      this.nb = 0;
      // Rauschboden: Minimum der letzten 2 s (8 Teilfenster à 0,25 s)
      this.SN = Math.max(4, Math.round(0.25 / bs));
      // Startwert −70 dB: Bis echte Messwerte vorliegen, entscheidet der Mindestpegel der Empfindlichkeit
      this.nmin = new Float32Array(8).fill(1e-7); this.ni = 0; this.nk = 0; this.ncur = Infinity; this.nf = 1e-7;
      // Kopplung: 99. Perzentil von Eingang/Wiedergabe je 0,5 s (erfasst auch kurze, laute Schläge);
      // das kleinste der letzten 8 Teilfenster zählt – so stört eigenes Mitspielen das Lernen nicht
      this.SQ = Math.max(8, Math.round(0.5 / bs));
      this.q = new Float32Array(this.SQ); this.qn = 0; this.qk = 0;
      this.pq = new Float32Array(8).fill(Infinity); this.pi = 0;
      this.learn = true;
      this.prior = Infinity;
    }

    setLearn(v) {
      if (v === this.learn) return;
      this.learn = v;
      this.qn = 0; this.qk = 0; this.nk = 0; this.ncur = Infinity; // angefangene Teilfenster verwerfen
    }

    /** Hüllkurve der Wiedergabe (R = Block mit 40 ms Vorausschau) als Maß für das erwartete Echo. */
    envelope(R) {
      const h = this.hold, n = h.length;
      h[this.hi] = R; this.hi = (this.hi + 1) % n;
      let hm = 0;
      for (let k = 1, i = this.hi; k <= this.win; k++) { i = i === 0 ? n - 1 : i - 1; if (h[i] > hm) hm = h[i]; }
      let f = this.ef * this.decF; if (hm > f) f = hm; this.ef = f;
      let sl = this.es * this.dec; if (0.1 * hm > sl) sl = 0.1 * hm; this.es = sl;
      return (this.renv = f > sl ? f : sl);
    }

    /** Block fertig: E = Eingangs-, R = Wiedergabe-Energie (nach Hochpass), xs = Startposition. Ergebnis: Hüllkurve. */
    close(xs, E, R) { return this.add(xs, E, this.envelope(R)); }

    /** Block mit fertiger Hüllkurve eintragen (der Rest-Kanal nutzt die Hüllkurve des Haupt-Kanals). */
    add(xs, E, renv) {
      if (this.learn) {
        if (E < this.ncur) this.ncur = E;
        if (++this.nk >= this.SN) {
          this.nmin[this.ni] = this.ncur; this.ni = (this.ni + 1) & 7; this.nk = 0; this.ncur = Infinity;
          let m = Infinity;
          for (let i = 0; i < 8; i++) if (this.nmin[i] < m) m = this.nmin[i];
          this.nf = m > 1e-12 ? m : 1e-12;
        }
        let rm = this.rmax * this.decS;
        if (renv > rm) rm = renv;
        this.rmax = rm;
        if (renv >= R_MIN && renv >= 0.1 * rm) this.q[this.qn++] = (E > this.nf ? E - this.nf : 0) / renv;
        if (++this.qk >= this.SQ) {
          if (this.qn >= this.SQ >> 2) {
            const a = this.q.subarray(0, this.qn).sort();
            this.pq[this.pi] = a[Math.floor(0.99 * (this.qn - 1))];
            this.pi = (this.pi + 1) & 7;
          }
          this.qn = 0; this.qk = 0;
        }
      }
      const i = this.nb & (this.NB - 1);
      this.bx[i] = xs; this.bE[i] = E; this.bR[i] = renv; this.bN[i] = this.nf;
      this.nb++;
      return renv;
    }

    /**
     * Gelernte Kopplung verwerfen: Die Vergleichsgrundlage hat sich geändert (Fenster, Latenz, Filter, Mix).
     * prior: Bis neue Werte vorliegen (0,5 s), gilt der bisherige Wert weiter (Zahl: dieser Wert).
     */
    forget(prior) {
      this.prior = typeof prior === 'number' ? prior : prior ? this.cLo() : Infinity;
      this.pq.fill(Infinity); this.qn = 0; this.qk = 0;
    }

    /** Gelernte Kopplung (Infinity = noch unbekannt). */
    cLo() {
      let m = Infinity;
      for (let i = 0; i < 8; i++) if (this.pq[i] < m) m = this.pq[i];
      return m < Infinity ? m : this.prior;
    }
  }

  /**
   * Echo-Vorhersage für die Klangerkennung: Wiedergabe ⊛ Filter des Wegs Lautsprecher → Mikrofon (geschätzt im
   * Hauptthread, siehe echoSteps/firSteps), in Echtzeit per FFT – gleichmäßig partitioniert, Überlappen-Sichern,
   * Blöcke von PB Samples (~10 ms). ep[P & HM] = erwartetes Echo im Mikrofon-Frame P (Eingangseinheit bei der
   * Verstärkung ig der Messung), gültig für P < ready. delta: Frames von der Ausgabe bis zum Mikrofon für Tap 0.
   */
  class EchoPred {
    constructor(H, sr) {
      this.HM = H - 1;
      this.PB = pow2(0.01 * sr);
      this.NF = this.PB << 1;
      this.p = fftPlan(this.NF);
      this.ep = new Float32Array(H);
      this.xr = new Float64Array(this.NF); this.xi = new Float64Array(this.NF);
      this.on = false; this.ready = -Infinity; this.pend = null;
    }

    /**
     * Neues Filter. Die Teilspektren entstehen schrittweise in run (eine FFT je Audio-Block); bis dahin rechnet das
     * bisherige Filter weiter. Ohne bisheriges Filter beginnt die Vorhersage K Blöcke in der Vergangenheit und holt
     * in wenigen Audio-Blöcken auf.
     */
    set(h, delta, ig) {
      const K = Math.ceil(h.length / this.PB);
      this.pend = { h, delta, ig, K, q: 0, Hr: [], Hi: [] };
    }

    /** Eine Teil-FFT des wartenden Filters; ist es vollständig, wird es übernommen. */
    stepPend(f) {
      const P = this.pend, PB = this.PB, NF = this.NF, HN = NF >> 1, q = P.q, h = P.h;
      const re = this.xr, im = this.xi;
      re.fill(0); im.fill(0);
      for (let i = 0; i < PB && q * PB + i < h.length; i++) re[i] = h[q * PB + i];
      fft(re, im, this.p, false);
      P.Hr.push(re.slice(0, HN + 1)); P.Hi.push(im.slice(0, HN + 1));
      if (++P.q < P.K) return;
      this.pend = null;
      const keep = this.on && this.K === P.K && this.ready > -Infinity;   // Verlauf (Eingangsspektren) gilt weiter
      this.Hr = P.Hr; this.Hi = P.Hi; this.delta = P.delta; this.ig = P.ig;
      if (keep) return;
      const K = P.K;
      this.Xr = []; this.Xi = [];
      for (let k = 0; k < K; k++) { this.Xr.push(new Float64Array(HN + 1)); this.Xi.push(new Float64Array(HN + 1)); }
      this.K = K; this.w = 0; this.cnt = 0;
      // Die erste vollständige Vorhersage gilt ab Mikrofon-Frame (Start + (K−1)·PB + delta): so weit zurück beginnen,
      // dass sie spätestens am aktuellen Frame ankommt
      this.next = Math.floor(f / PB) * PB - (K + 1 + Math.ceil(P.delta / PB)) * PB;
      this.ready = -Infinity;
      this.on = true;
    }

    off() { this.on = false; this.ready = -Infinity; this.pend = null; }

    /** Fertige Ausgabe-Blöcke (ohist bis fEnd) verarbeiten – höchstens max je Aufruf. */
    run(oh, fEnd, max) {
      if (this.pend) this.stepPend(fEnd);
      if (!this.on) return;
      const PB = this.PB, NF = this.NF, HN = NF >> 1, HM = this.HM, K = this.K, xr = this.xr, xi = this.xi, p = this.p, ep = this.ep;
      while (max-- > 0 && this.next + PB <= fEnd) {
        const s = this.next;
        for (let i = 0; i < NF; i++) xr[i] = oh[(s - PB + i) & HM];
        xi.fill(0);
        fft(xr, xi, p, false);
        const w = this.w = this.w + 1 === K ? 0 : this.w + 1;
        this.Xr[w].set(xr.subarray(0, HN + 1)); this.Xi[w].set(xi.subarray(0, HN + 1));
        // Y = Σ H_q · X_{j−q} (halbes Spektrum; das Signal ist reell)
        xr.fill(0); xi.fill(0);
        for (let q = 0, ix = w; q < K; q++, ix = ix === 0 ? K - 1 : ix - 1) {
          const Ar = this.Xr[ix], Ai = this.Xi[ix], Br = this.Hr[q], Bi = this.Hi[q];
          for (let k = 0; k <= HN; k++) {
            const a = Ar[k], b = Ai[k], c = Br[k], d = Bi[k];
            xr[k] += a * c - b * d; xi[k] += a * d + b * c;
          }
        }
        for (let k = HN + 1; k < NF; k++) { xr[k] = xr[NF - k]; xi[k] = -xi[NF - k]; }
        fft(xr, xi, p, true);
        const o = s + this.delta;
        for (let i = 0; i < PB; i++) ep[(o + i) & HM] = xr[PB + i] / NF;
        this.next = s + PB;
        if (++this.cnt >= K) this.ready = o + PB;
      }
    }
  }

  class Track {
    constructor(i) { this.i = i; this.g = 0; this.fading = []; this.reset(); }
    reset() {
      this.layers = []; this.redo = [];
      this.len = 0; this.state = 'empty';
      this.endAt = null;                            // Zeitachsen-Position des automatischen Rundenendes
    }
    /** Puffer der ersten Schicht (Grundaufnahme) – null, solange nichts aufgenommen ist. */
    get buf() { return this.layers.length ? this.layers[0].buf : null; }
  }

  class LoopCore {
    constructor(sr, post) {
      this.sr = sr;
      this.post = post;
      let H = 1 << 18;
      while (H < 6 * sr) H <<= 1;                   // Eingangs-Historie ≥ 6 s, auch bei 96/192 kHz
      this.H = H; this.HM = H - 1;
      this.hist = new Float32Array(H);
      this.ohist = new Float32Array(H);             // was tatsächlich ausgegeben wurde (nach dem Limiter)
      this.echoOn = true;                           // Wiedergabe aus neuen Schichten herausrechnen
      this.dubEnd = 'stop';                         // Rundenende: 'stop' beendet, 'replace' nimmt neu auf
      this.autoStart = true;                        // Aufnahmen starten beim ersten Ton (nur mit Loop; ohne Loop sofort)
      this.setSens('normal');                       // Empfindlichkeit der Klangerkennung
      this.det = new Detect(sr);                    // Klangerkennung
      this.dx = 0;                                  // nächste Zeitachsen-Position für die Klangerkennung
      this.LA = Math.round(0.04 * sr);              // Vorausschau der Wiedergabe-Hüllkurve
      this.cFir = -1;                               // Echo-Kopplung aus der letzten Analyse (je Verstärkung²)
      this.eT = null;                               // gemessene Roundtrip-Zeit des Echos (Frames) aus der Analyse
      this.calOk = false;                           // Latenz wurde gemessen: Echo liegt zeitlich genau
      this.LA2 = Math.round(0.008 * sr);            // Vorausschau bei bekannter Verzögerung
      this.f = 0;                                   // Frame am Beginn des nächsten Blocks
      this.ig = 1; this.igT = 1;                    // Eingangsverstärkung (geglättet / Ziel)
      this.mon = 0; this.monT = 0;                  // Mithören
      this.rtl = Math.round(0.08 * sr);             // Latenzausgleich in Frames
      this.sm = 1 - Math.exp(-1 / (0.005 * sr));    // ~5 ms Glättung gegen Klicks
      this.XF = Math.max(16, Math.round(0.008 * sr)); // Blenden an Schnittstellen
      this.minFirst = Math.round(0.25 * sr);
      this.maxLen = Math.round(180 * sr);           // max. 3 Minuten pro Aufnahme
      this.budget = 36e6;                           // max. Samples aller Schichten (≈ 144 MB)
      this.fullEq = false;                          // Speicher voll, weil nur Schichten mit verschiedenem EQ übrig sind
      this.tracks = [];
      for (let i = 0; i < NT; i++) this.tracks.push(new Track(i));
      this.L = 0; this.origin = 0; this.playing = false;
      this.loop = true; this.loopWant = true;       // Loop an (wiederholen) oder aus (einmal bis zum Ende)
      this.pos = 0;                                 // Position im Stand (Frames, 0 ≤ pos < L): hier geht es weiter
      this.seekTo = null;                           // Sprung während der Wiedergabe: Ziel, sobald ausgeblendet
      this.seekId = 0;                              // Kennung des zuletzt bearbeiteten Sprungs (Oberfläche)
      this.endX = null;                             // Frame, an dem die Wiedergabe ohne Loop das Ende erreicht hat
      this.segX = 0;                                // ab diesem Frame gilt der aktuelle Ursprung (Start, Sprung, Loop-Wechsel)
      this.tapQ = null;                             // Tipp während eines Sprungs: wartet, bis der neue Ursprung gilt
      this.smSeek = 1 - Math.exp(-1 / (0.0015 * sr)); // schnelle Ausblende vor einem Sprung (~1,5 ms)
      this.ops = []; this.open = null; this.uid = 0;
      this.jobs = [];
      this.lim = new Limiter(sr);
      this.mix = new Float32Array(4096);
      this.tmp = new Float32Array(4096);
      this.ltmp = new Float32Array(4096);           // eine Schicht mit eigenem EQ, vor dem Dazumischen
      this.meq = new EqProc(sr);                    // Master-EQ auf die Summe aller Schichten
      this.meqp = null; this.meqv = 0;              // seine Parameter und deren Version
      this.mEvery = Math.round(sr / 30); this.mCount = 0;
      this.pEvery = Math.round(sr * 0.12); this.pCount = 0;
      this.ipk = 0; this.rpk = 0; this.clips = 0; this.opk = 0;
      this.calib = null; this.trash = null;
      this.ltrash = null;                           // zuletzt entfernte Spur { t, ly, k } – für „Rückgängig“
      this.preN = Math.round(8 * sr);               // Vorlauf für die Echo-Schätzung (s. startPre)
      this.playX = 0;                               // Zeitachsen-Position, ab der die Wiedergabe läuft
      this.monLast = -Infinity;                     // bis hierher war Mithören an (Frame)
      this.micLast = -Infinity;                     // bis hierher fehlte das Mikrofon-Signal (Frame)
      // Klangerkennung mit Echo-Vorhersage: Das Filter aus der Echo-Analyse läuft in Echtzeit über die
      // Wiedergabe (EchoPred); ein zweiter Kanal (detR) vergleicht den Rest Eingang − Vorhersage.
      this.pred = new EchoPred(H, sr);
      this.detR = new Detect(sr);
      this.useP = false;                            // Rest-Kanal wird gerade gespeist
      this.pFrom = 0;                               // erster Block des Rest-Kanals mit echtem Rest
      this.cRprior = Infinity;                      // Rest-Kopplung, bis der Rest-Kanal selbst gelernt hat
      this.snapLen = 0;                             // Länge des Schnappschusses hinter dem aktuellen Filter
      this.pv1 = 0; this.pv2 = 0;                   // Hochpass der Vorhersage
      this.peR = 0; this.pcx = 0; this.ppp = 0;     // Blocksummen: Rest², Eingang·Vorhersage, Vorhersage²
      this.pg = 1; this.pgS = 0; this.pgP = 0; this.pgW = 0; // nachgeführte Echo-Lautstärke (z. B. Lautstärketasten)
      this.pgL = Math.exp(-this.det.B / (0.5 * sr));
      this.detKey = -1;                             // Grundlage der gelernten Kopplung (Fenster, Vorausschau)
      this.esnap = null; this.snapNext = 0;         // Schnappschuss der Wiedergabe für eine Echo-Schätzung (maybeSnap)
      this.gen = 0;                                 // Generation des Klangwegs: steigt bei anderem Mikrofon/Lautsprecher
      this.resetAt = -Infinity;                     // ab hier gilt der neue Klangweg (Frame)
      this.igAt = -Infinity;                        // letzte Änderung der Eingangsverstärkung (Frame)
      this.mixSig = 0; this.mixAt = 0;              // Zusammensetzung der Wiedergabe und wann sie sich zuletzt änderte
      this.eqSig = 0; this.eqAt = -Infinity;        // Stand der EQs und wann er sich zuletzt änderte (Kopplung, s. coupling)
      this.snapMix = -1;                            // Stand der Wiedergabe, aus dem das aktuelle Filter geschätzt ist
      this.post({ type: 'ready', D: this.lim.D, sr });
    }

    // ───────────────────────── Nachrichten vom Hauptthread ─────────────────────────
    handle(m) {
      if (!m || typeof m !== 'object') return;
      const ti = m.t | 0;
      switch (m.type) {
        case 'tap': this.tap(ti, m.x, !!m.rec); break;   // rec: „Aufnehmen“ – im Stand spielt es dabei ab
        case 'play':
          for (const t of this.tracks) t.endAt = null;
          if (this.L > 0 && !this.playing) { this.startTransport(m.pos != null ? m.pos : this.pos); this.emitState(); }
          break;
        case 'pause': this.pause(this.clampX(m.x)); break; // Pause: Position bleibt (laufende Aufnahme endet)
        case 'stop': this.stop(this.clampX(m.x)); break;   // Stopp: wie Pause, dann zurück an den Anfang
        case 'seek': this.seek(m.pos, m.id); break;
        case 'import': this.importBuf(m); break;
        case 'lmute': {
          const t = this.tracks[ti];
          const ly = t && t.layers.find((l) => l.id === m.id);
          if (ly) { this.flush(t); ly.muted = !!m.v; this.emitState(); }
          break;
        }
        case 'lvol': {
          // Lautstärke einer Schicht: wirkt sofort und weich; „commit“ (Regler losgelassen) meldet den Zustand
          const t = this.tracks[ti], v = +m.v;
          const ly = t && (t.layers.find((l) => l.id === m.id) || t.redo.find((l) => l.id === m.id));
          if (ly && Number.isFinite(v)) { ly.vol = Math.max(0, Math.min(VMAX, v)); if (m.commit) this.emitState(); }
          break;
        }
        case 'leq': {
          // EQ einer Schicht: wirkt sofort und gleitend; „commit“ (losgelassen) meldet den Zustand
          const t = this.tracks[ti];
          const ly = t && (t.layers.find((l) => l.id === m.id) || t.redo.find((l) => l.id === m.id));
          if (ly) {
            // Läuft gerade das Zusammenführen (setzt gleiche EQs voraus): merken, danach anwenden – nicht den ganzen
            // Auftrag in diesem Audio-Block erzwingen (Aussetzer)
            if (ly.merging) ly.eqWait = m.eq;
            else { this.setLayerEq(ly, m.eq); if (m.commit) this.emitState(); }
          }
          break;
        }
        case 'meq': this.meqp = eqSanitize(m.eq); this.meqv++; this.meq.set(this.meqp); break;
        case 'undo': this.undo(ti); break;
        case 'redo': this.redo(ti); break;
        case 'ldel': this.delLayer(ti, m.id); break;      // eine beliebige Spur entfernen
        case 'lundel': this.undelLayer(); break;          // … und zurückholen („Rückgängig“)
        case 'clearAll': this.clearAll(); break;
        case 'restore': this.restore(); break;
        case 'dropTrash': this.trash = null; this.ltrash = null; break;
        case 'commit':
          // App wird verlassen: genau jetzt beenden (das Mikrofon schließt gleich)
          if (this.open) { this.close(this.open, this.f - 1, true); this.emitState(); }
          break;
        case 'config':
          if (m.rtl != null) this.rtl = Math.max(0, Math.min(Math.round(this.sr * 0.6), Math.round(+m.rtl) || 0));
          if (m.inGain != null) {
            const v = Math.max(0, Math.min(16, +m.inGain || 0));
            if (v !== this.igT) this.igAt = this.f;    // Daten davor haben eine andere Verstärkung
            this.igT = v;
          }
          if (m.monitor != null) this.monT = m.monitor ? 1 : 0;
          if (m.echo != null) this.echoOn = !!m.echo;
          if (m.dubEnd != null) this.dubEnd = m.dubEnd === 'replace' ? 'replace' : 'stop';
          if (m.loop != null) { this.loopWant = !!m.loop; this.applyLoop(); }
          if (m.autoStart != null) this.autoStart = !!m.autoStart;
          if (m.sens != null) this.setSens(m.sens);
          if (m.aligned != null) this.calOk = !!m.aligned;
          if (m.echoReset) {
            this.eT = null; this.cFir = -1;
            if (m.path) {
              // Anderer Klangweg (Mikrofon, Lautsprecher, Kopfhörer): Filter und alles davor Gemessene verwerfen
              this.gen++; this.pred.off(); this.esnap = null; this.cRprior = Infinity;
              this.resetAt = this.f + Math.round(0.3 * this.sr);  // Mikrofon braucht einen Moment für den Wechsel
            }
          }
          break;
        case 'efir':
          if (m.gen != null && +m.gen !== this.gen) break;   // stammt noch vom vorigen Klangweg
          if (m.h) this.setFir(m);
          else if (m.mix != null) this.snapNext = this.f + Math.round(20 * this.sr); // nichts Brauchbares: später wieder
          break;
        case 'echoFix': this.echoFix(ti, m); break;
        case 'echoInfo':
          if (m.gen != null && +m.gen !== this.gen) break;
          if (m.q >= 0 && m.q < 1e6 && m.ig > 0) this.cFir = m.q / (m.ig * m.ig);
          if (Number.isFinite(+m.lag) && Number.isFinite(+m.rtl)) this.eT = Math.round(+m.lag + +m.rtl - this.lim.D);
          break;
        case 'calib': this.calibStart(m.id); break;
        case 'calibStop': this.calibStop(m.id); break;
        case 'export': this.exportData(); break;
        case 'state': this.emitState(); break;
      }
    }

    clampX(x) {
      const now = this.f;
      x = Math.round(+x);
      if (!(x <= now)) x = now;                 // NaN oder Zukunft
      if (x < now - this.sr) x = now - this.sr; // veraltete Nachricht
      return x;
    }

    /** „Aufnehmen“ (Taste oder Fußpedal): beginnt bzw. beendet eine Aufnahme; rec: im Stand spielt es dabei ab. */
    tap(ti, x, rec) {
      const t = this.tracks[ti];
      if (!t) return;
      x = this.clampX(x);
      const op = this.open;
      if (op) {
        this.close(op, x);
        if (op.t === t) { this.emitState(); return; }
      } else if ((this.playing || !this.loop) && t.endAt !== null && x >= t.endAt - this.snapN(t) && x <= t.endAt + this.graceN(t)) {
        // Stopp-Tipp kurz nach dem automatischen Ende (Rundenende, ohne Loop auch das Ende der Aufnahme):
        // gehört noch zur fertigen Schicht – startet weder eine neue Schicht noch die Wiedergabe
        t.endAt = null;
        this.emitState();
        return;
      }
      t.endAt = null;
      if (!t.layers.length) this.startRec(t, x);
      else if (!this.playing) {
        // „Aufnehmen“ im Stand: Die Wiedergabe startet ab der Linie, und eine neue Schicht nimmt ab dort auf (läuft noch
        // eine Ausblende, erst nach dem Sprung – process). Kann keine beginnen (Speicher voll, ohne Loop am Ende),
        // startet auch die Wiedergabe nicht – sonst liefe sie, ohne dass aufgenommen wird.
        if (rec && !this.canDub(t, this.pos)) { this.emitState(); return; }
        this.startTransport(this.pos);
        if (rec) { if (this.seekTo !== null) this.tapQ = { ti, x: this.f, ready: true }; else this.startDub(t, this.f, true); }
      } else if (this.seekTo !== null) {
        // Sprung läuft noch (Ausblende): Die neue Schicht braucht den neuen Ursprung – nach dem Sprung beginnen (process)
        this.tapQ = { ti, x };
      } else this.startDub(t, x);
      this.emitState();
    }

    /**
     * Wiedergabe ab Position pos. Klingt noch etwas (gerade erst angehalten, Ausblende läuft), wird wie bei einem
     * Sprung erst ausgeblendet – ein neuer Ursprung mitten im Klang knackte.
     */
    startTransport(pos) {
      const L = this.L;
      pos = L > 0 ? Math.max(0, Math.min(L - 1, Math.round(+pos || 0))) : 0;
      this.refill(pos);
      this.playing = true; this.playX = this.f; this.endX = null;
      if (this.audible()) { this.seekTo = pos; return; }
      this.origin = this.f - pos; this.pos = pos; this.seekTo = null; this.segX = this.f;
      // Klingt noch ein Rest (unter −60 dB): Filter frisch, sonst klänge der alte Inhalt im EQ an der neuen Stelle nach
      for (const t of this.tracks) if (t.g > 0) for (const ly of t.layers) if (ly.eq) ly.eq.settle();
    }

    /**
     * Läuft noch das Einsetzen der ersten Aufnahme (Job 'fill'), soll es dort weitermachen, wo die Wiedergabe jetzt liest
     * (nach Start, Sprung): von vorn ab dieser Stelle – Kopieren ist wiederholbar, es wird höchstens doppelt kopiert.
     */
    refill(pos) {
      for (const j of this.jobs) {
        if (j.kind !== 'fill' || j.done >= j.n1) continue;
        let s = mod(pos - j.off, j.len);
        if (s >= j.n1) s = 0;
        j.start = s; j.done = 0;
      }
    }

    /** Klingt die Wiedergabe noch hörbar (Spur-Verstärkung über −60 dB)? */
    audible() { for (const t of this.tracks) if (t.g > 1e-3) return true; return false; }

    /** Position, die an Zeitachsen-Position x zu hören war (mit Loop zyklisch, ohne Loop 0 … L; nach dem Ende 0). */
    posAt(x) {
      const L = this.L;
      if (!(L > 0)) return 0;
      const v = Math.round(Math.max(x, this.segX) - this.origin);
      if (this.loop) return mod(v, L);
      return v < 0 || v >= L ? 0 : v;
    }

    /**
     * Pause: Eine offene Aufnahme endet genau hier, die Position bleibt für „Abspielen“ – mit und ohne Loop.
     * Nach der ersten Aufnahme steht sie am Anfang.
     */
    pause(x) {
      for (const t of this.tracks) t.endAt = null;
      const op = this.open, first = !!(op && op.first);
      if (op) this.close(op, x, true);
      if (first) this.pos = 0;                                     // erste Aufnahme: Wiedergabe beginnt am Anfang
      else if (this.seekTo !== null) this.pos = this.seekTo;       // Sprung noch nicht vollzogen: dort weiter
      else if (this.playing) this.pos = this.posAt(x);
      this.seekTo = null; this.tapQ = null;
      this.playing = false;
      this.emitState();
    }

    /** Stopp: wie Pause (eine offene Aufnahme endet genau hier), danach steht die Position wieder am Anfang. */
    stop(x) {
      for (const t of this.tracks) t.endAt = null;
      if (this.open) this.close(this.open, x, true);
      this.seekTo = null; this.tapQ = null;
      this.playing = false; this.pos = 0;
      this.emitState();
    }

    /**
     * Position setzen (Linie verschoben). Im Stand sofort; während der Wiedergabe nach kurzer Ausblende (process).
     * Während einer Aufnahme (auch beim Warten auf den ersten Ton) nicht – die Schicht hängt am Ursprung.
     * Die Kennung wird immer bestätigt, damit die Oberfläche ihre vorläufige Anzeige aufgibt.
     */
    seek(pos, id) {
      if (id != null && Number.isFinite(+id)) this.seekId = +id;
      const L = this.L;
      pos = Math.round(+pos);
      if (!(L > 0) || this.open || !Number.isFinite(pos)) { this.emitState(); return; }
      pos = Math.max(0, Math.min(L - 1, pos));
      this.refill(pos);
      for (const t of this.tracks) t.endAt = null;
      this.endX = null;
      if (this.playing && this.audible()) { this.seekTo = pos; return; }  // Zustand folgt nach dem Sprung
      if (this.playing) { this.origin = this.f - pos; this.segX = this.f; }
      this.seekTo = null;
      this.pos = pos;
      this.emitState();
    }

    /** Sprung vollziehen: Ab Frame x klingt Position seekTo. Filter beginnen frisch (der alte Klang ist ausgeblendet). */
    applySeek(x) {
      const pos = this.seekTo;
      this.seekTo = null;
      if (pos === null || !(this.L > 0)) return;
      this.origin = x - pos; this.pos = pos; this.endX = null; this.segX = x;
      for (const t of this.tracks) for (const ly of t.layers) if (ly.eq) ly.eq.settle();
      this.emitState();
    }

    /**
     * Ohne Loop am Ende angekommen (Frame E): anhalten, Position auf den Anfang. Eine wartende Schicht wird verworfen;
     * eine laufende endet von selbst an ihrem Ende (= E), sobald ihr Eingang angekommen ist (runOp).
     */
    endPlay(E) {
      this.playing = false; this.pos = 0; this.endX = E; this.seekTo = null; this.tapQ = null;
      const op = this.open;
      if (op && op.arm) { op.t.endAt = E; this.disarm(op); this.event('endNoRec', op.t.i); }   // später Abbruch-Tipp: zählt noch dazu
      else if (op && op.k === 'dub' && op.end > E) op.end = E;
      this.emitState();
    }

    /**
     * Loop an/aus übernehmen – nicht während einer Aufnahme (deren Ende hängt davon ab; dann danach, siehe process).
     * Ohne Loop endet die Wiedergabe am Ende der laufenden Runde: Ursprung auf deren Anfang legen.
     */
    applyLoop() {
      if (this.open || this.loopWant === this.loop) return;
      const L = this.L, XF = this.XF, M = XF + 2048;              // Abstand zum Ende: Ausblende plus größter Block
      if (this.playing && L > 0 && this.seekTo === null) {
        if (!this.loopWant && L - mod(this.f - this.origin, L) < M) return;   // Runde endet gleich: erst nach dem Umlauf
        if (this.loopWant && this.origin + L - this.f < M) return;         // Ausblende am Ende läuft schon: zu Ende bringen
      }
      this.loop = this.loopWant;
      if (!this.loop && this.playing && L > 0 && this.seekTo === null) { this.origin = this.f - mod(this.f - this.origin, L); this.segX = this.f; }
      this.emitState();
    }

    /**
     * Loop-Naht der ersten Aufnahme an den Loop-Zustand angleichen (Differenz addieren bzw. abziehen, betrifft nur die
     * ersten XF Samples). Nicht, während genau dieser Bereich gelesen wird – dann im nächsten Block.
     */
    syncSeam(n) {
      const want = this.loop;
      for (const t of this.tracks) {
        for (const ly of t.layers) {
          if (!ly.seam || ly.seamOn === want) continue;
          const b = ly.buf, d = ly.seam, len = b.length;
          if (t.g > 0 || this.playing) {
            const p = mod(this.f - this.origin, len);
            if (p < d.length || p + n + d.length >= len) continue;   // der Bereich klingt gleich: später
          }
          const sg = want ? 1 : -1;
          for (let j = 0; j < d.length && j < len; j++) b[j] += sg * d[j];
          ly.seamOn = want;
        }
      }
    }

    newLayer(len, buf) {
      // full: reicht über die ganze Länge (erste Aufnahme, geladene Datei) – auch wo sie still ist (Anzeige als Clip)
      return { id: ++this.uid, buf: buf || new Float32Array(len), muted: false, vol: 1, g: 1, peaks: new Float32Array(BINS), pdirty: false, merging: false, ver: 0, next: null, xf: 0, fixed: false, hold: false, until: 0, eqp: null, eq: null, eqv: 0, eqWait: null, name: '', full: false };
    }

    /**
     * Audiodatei als Schicht übernehmen (m.buf: mono, Abtastrate des Kerns; wird übernommen, nicht kopiert).
     * Ohne Inhalt: erste Schicht, legt die Länge fest; Wiedergabe steht am Anfang. Sonst: weitere Schicht derselben
     * Länge (die Oberfläche kürzt bzw. füllt mit Stille auf). Antwort: 'importDone' { id, ok, why, first }.
     */
    importBuf(m) {
      const b = m.buf, t = this.tracks[0];
      const done = (ok, why, first) => this.post({ type: 'importDone', id: m.id, ok, why: why || '', first: !!first });
      if (!(b instanceof Float32Array) || !b.length) { done(false, 'bad'); return; }
      if (this.open) { done(false, 'busy'); return; }               // erst die laufende Aufnahme beenden
      for (let i = 0; i < b.length; i += 997) if (!Number.isFinite(b[i])) { done(false, 'bad'); return; }
      const name = typeof m.name === 'string' ? m.name.slice(0, 60) : '';
      const first = !t.layers.length;
      if (first) {
        if (b.length < this.minFirst) { done(false, 'short'); return; }
        if (b.length > this.maxLen) { done(false, 'long'); return; }
      } else if (b.length !== t.len) { done(false, 'len'); return; }
      if (!first) this.flush(t);
      if (!this.ensureRoom(b.length)) { done(false, this.fullEq ? 'fullEq' : 'full'); return; }
      const ly = this.newLayer(b.length, b);
      ly.name = name; ly.g = 0; ly.full = true;                     // weich einblenden, falls gerade abgespielt wird
      if (first) {
        this.ops.length = 0;
        t.layers = [ly]; t.redo = []; t.len = b.length; t.state = 'play'; t.g = 0; t.endAt = null;
        this.L = b.length; this.origin = this.f; this.playing = false; this.playX = this.f;
        this.pos = 0; this.seekTo = null; this.endX = null; this.segX = this.f;
      } else {
        t.layers.push(ly); t.redo.length = 0;
      }
      const p = m.peaks;
      if (p instanceof Float32Array && p.length === BINS && p.every((v) => v >= 0 && v < 1e3)) { ly.peaks = p; this.sendPeaks(t, ly); }
      else this.queuePeaks(t, ly);
      this.emitState();
      done(true, '', first);
    }

    /** EQ einer Schicht (bereinigt). Ein Filter entsteht erst, wenn der EQ zum ersten Mal etwas bewirkt. */
    setLayerEq(ly, v) {
      const p = eqSanitize(v);
      ly.eqp = p; ly.eqv++;
      if (!ly.eq) {
        if (eqFlat(p)) return;
        ly.eq = new EqProc(this.sr);                // startet neutral und gleitet zum Ziel
      }
      ly.eq.set(p);
    }

    /** Jede Aufnahme merkt sich Latenz und Ursprung ihres Starts – spätere Änderungen verschieben nichts. */
    newOp(k, t, x) {
      return {
        k, t, x0: x, x1: Infinity, nx: x, rtl: this.rtl, org: this.origin, tape: null, first: false, buf: null, layer: null, tail: null, fill: null,
        ref: null, refTape: null, echoOk: true, ig: this.igT, pre: null,
        arm: false, xa: x, xon: x, scan: x, ba: 0, bi: 0, hits: 0,                    // Warten auf den ersten Ton
        mode: '', end: Infinity, bak: null, bakR: null, rv: null, rk: 0, rvDone: 0,    // Rundenende
        lin: false,                                                                    // ohne Loop: endet am Ende
      };
    }

    /** Erste Aufnahme: legt die Looplänge fest. */
    startRec(t, x) {
      const op = this.newOp('rec', t, x);
      op.first = true;
      if (this.autoStart && this.loop) this.arm(op, x); else this.begin(op, x);   // ohne Loop: sofort ab dem Tippen
      this.ops.push(op); this.open = op;
    }

    /** Overdub: legt eine neue, leere Schicht an und nimmt in sie hinein auf. */
    /**
     * Kann im Stand ab Position pos eine neue Schicht beginnen? Sonst Meldung (ohne Loop am oder kurz vor dem Ende,
     * Speicher voll). Schafft dabei Platz wie startDub – das danach mit ready nicht noch einmal prüft.
     */
    canDub(t, pos) {
      if (!this.loop && t.len - pos < this.minFirst) { this.event('atEnd', t.i); return false; }
      this.flush(t);
      if (!this.ensureRoom(this.echoOn ? 2 * (t.len + this.preN) : t.len)) { this.event(this.fullEq ? 'fullEq' : 'full', t.i); return false; }
      return true;
    }

    /**
     * Neue Schicht ab Zeitachsen-Position x. ready: canDub hat schon Platz geschafft – nicht noch einmal flush(), sonst
     * liefe eine gerade begonnene Zusammenführung in einem Stück im Audio-Thread (Aussetzer) statt nach und nach.
     */
    startDub(t, x, ready) {
      if (x < this.segX) x = this.segX;                       // Tipp vor dem Start/Sprung: ab dort
      // Ohne Loop am oder kurz vor dem Ende (unter 1/4 s): keine fast leere Spur – die Wiedergabe endet gleich
      if (!this.loop && this.origin + t.len - x < this.minFirst) { this.event('endNoRec', t.i); return; }
      if (!ready) {
        this.flush(t);
        if (!this.ensureRoom(this.echoOn ? 2 * (t.len + this.preN) : t.len)) { this.event(this.fullEq ? 'fullEq' : 'full', t.i); return; }
      }
      const ly = this.newLayer(t.len);
      t.layers.push(ly);
      const op = this.newOp('dub', t, x);
      op.buf = ly.buf; op.layer = ly; op.mode = this.loop ? this.dubEnd : 'stop';   // „Neu aufnehmen“ nur mit Loop
      if (this.echoOn) op.ref = new Float32Array(t.len);
      if (this.autoStart && this.loop) this.arm(op, x); else this.begin(op, x);   // ohne Loop: sofort ab dem Tippen
      this.ops.push(op); this.open = op;
    }

    /** Wartet auf den ersten Ton; geprüft wird ab kurz nach dem Tipp (Tippgeräusch zählt nicht). */
    arm(op, x) {
      op.arm = true; op.xa = x; op.x0 = op.nx = x;
      op.scan = x + Math.round(GUARD * this.sr);
      op.ba = op.bi = this.det.nb; op.hits = 0;
      op.t.state = 'wait';
    }

    /** Die Aufnahme beginnt an Zeitachsen-Position x (beim Tippen oder beim erkannten Einsatz). */
    begin(op, x) {
      const t = op.t;
      op.arm = false; op.x0 = op.nx = op.xon = x; op.rtl = this.rtl; op.ig = this.igT;
      if (op.k === 'dub') {
        t.redo.length = 0;
        t.state = 'dub';
        if (op.ref) this.startPre(op);
        // Ohne Loop (lin): spätestens am Ende der Aufnahme – dort ausgeblendet, nichts läuft über den Anfang
        op.lin = !this.loop;
        op.end = op.lin ? op.org + t.len : op.mode === 'stop' ? x + t.len : Infinity;
        if (op.mode === 'replace') {
          const G = this.revertN(t) + Math.round(0.5 * this.sr);
          op.bak = new Float32Array(G);
          if (op.ref) op.bakR = new Float32Array(G);
        }
      } else {
        t.state = 'rec';
        op.tape = new Tape();
        if (!op.first && this.echoOn) op.refTape = new Tape();
      }
    }

    /** Warten abbrechen: Es wurde noch nichts aufgenommen. */
    disarm(op) {
      this.drop(op);
      const t = op.t, ly = op.layer;
      if (ly) { const i = t.layers.indexOf(ly); if (i >= 0) t.layers.splice(i, 1); }
      t.state = t.layers.length ? 'play' : 'empty';
      this.maybeReset();
    }

    /** Tipp kurz vor dem Rundenende: Die Runde wird trotzdem fertig aufgenommen. */
    snapN(t) { return Math.min(Math.round(0.5 * this.sr), Math.round(0.15 * t.len)); }
    /** So lange nach dem automatischen Ende gilt ein Tipp noch als „Stopp“. */
    graceN(t) { return Math.min(Math.round(0.4 * this.sr), Math.round(0.2 * t.len)); }
    /** „Neu aufnehmen“: Stopp so kurz nach Rundenbeginn behält die vorige, vollständige Runde. */
    revertN(t) { return Math.min(Math.round(1.0 * this.sr), Math.round(0.25 * t.len)); }

    /**
     * Empfindlichkeit: Abstand zum Rauschboden und Mindestpegel, ab dem ein Ton zählt.
     * hoch: auch sanftes Spiel (−60 dBFS) · mittel: normales Spiel (−50 dBFS) · niedrig: nur kräftig (−40 dBFS)
     */
    setSens(v) {
      const S = { high: [8, 1e-6], normal: [16, 1e-5], low: [40, 1e-4] }[v] || [16, 1e-5];
      this.sens = v in { high: 1, normal: 1, low: 1 } ? v : 'normal';
      this.kNoise = S[0]; this.eMin = S[1];
    }

    /** Schwelle für neuen Klang in einem Block (K: Abstand zum erwarteten Echo bzw. Rest). */
    thr(c, R, N, K = K_ECHO) {
      let p = K * c * R;
      const q = this.kNoise * N;
      if (q > p) p = q;
      return p > this.eMin ? p : this.eMin;
    }

    /** Gelernte Kopplung Lautsprecher → Mikrofon (Energieverhältnis). */
    coupling() {
      if (this.monT > 0 || this.mon > 0) return 0;      // Mithören nur mit Kopfhörern: kein Echo
      let c = this.det.cLo();
      if (!(c < Infinity)) c = C_DEF;
      // Obergrenze aus der letzten Echo-Analyse – schützt davor, dass Mitspielen als Echo gelernt
      // wird. Mit 8-fachem Spielraum (≈ 9 dB), falls die Wiedergabe inzwischen lauter ist.
      if (this.cFir >= 0) { const cap = 8 * this.cFir * this.ig * this.ig; if (cap < c) c = cap; }
      // Nach einer EQ-Änderung passt die gelernte Kopplung womöglich nicht mehr (andere Klangfarbe, anderer Weg zum
      // Mikrofon). Bis sie neu gelernt ist (Minimum über 4 s), vorsichtshalber ~5 dB höher: kein Fehlstart auf Echo.
      if (this.f - this.eqAt < 4 * this.sr) c *= 3;
      return c;
    }

    /**
     * Kanal der Klangerkennung: der Rest nach der Echo-Vorhersage, sobald seine Kopplung gelernt ist und seine
     * Schwelle unter der des Eingangs liegt – sonst der Eingang selbst.
     */
    chan() {
      if (this.useP && K_RES * this.detR.cLo() < K_ECHO * this.coupling()) return this.detR;
      return this.det;
    }

    /** Wartende Aufnahme: neue Blöcke der Klangerkennung prüfen; mehrere Blöcke in Folge über der Schwelle starten. */
    scan(op) {
      const d = this.chan(), M = d.NB - 1, res = d === this.detR;
      if (op.bi < d.nb - M) op.bi = d.nb - M;
      const c = res ? d.cLo() : this.coupling(), K = res ? K_RES : K_ECHO, from = res ? this.pFrom : 0;
      for (; op.bi < d.nb; op.bi++) {
        const i = op.bi & M;
        if (d.bx[i] < op.scan || op.bi < from) { op.hits = 0; continue; }
        if (d.bE[i] > this.thr(c, d.bR[i], d.bN[i], K)) {
          // Erste Schicht (kein Echo, aber Hantier-Geräusche): 3 Blöcke = 12 ms; Overdubs: 2 Blöcke
          const need = op.first ? 3 : 2;
          if (++op.hits >= need) { this.trigger(op, op.bi - need + 2, c, d); return; }
        } else op.hits = 0;
      }
    }

    /**
     * Einsatz erkannt. Der echte Beginn kann früher liegen – leiser Anschlag oder eigenes Spiel,
     * das anfangs von lauten Stellen des Loops verdeckt war. Deshalb rückwärts suchen, solange
     * eigener Klang erkennbar über Echo und Rauschen liegt (Lücken < 50 ms zählen nicht als
     * Pause), höchstens 1 s (mit Echo-Vorhersage 150 ms). Gestartet wird mit kurzem Vorlauf.
     */
    trigger(op, b, c, d = this.det) {
      const M = d.NB - 1, res = d === this.detR, K = res ? K_RES : K_ECHO;
      // Rest-Kanal: Das Echo verdeckt den Anfang kaum noch – höchstens 150 ms zurück (sonst bis 1 s)
      const back = Math.ceil(((res ? 0.15 : 1) * this.sr) / d.B);
      const lo = Math.max(op.ba, d.nb - M, b - back, res ? this.pFrom : 0);
      const gap = Math.max(4, Math.round((0.05 * this.sr) / d.B));
      let j = b - 1, run = 0;
      for (let k = b - 2; k >= lo; k--) {
        const i = k & M;
        if (d.bx[i] < op.xa) break;
        const E = d.bE[i];
        if (E > 0.5 * (K * c * d.bR[i] + this.kNoise * d.bN[i]) && E > 0.5 * this.eMin) { j = k; run = 0; } else if (++run >= gap) break;
      }
      const xon = d.bx[j & M];
      let x0 = xon - Math.round(PRE * this.sr);
      if (x0 < op.xa) x0 = op.xa;
      this.begin(op, x0);
      op.xon = Math.max(xon, x0);                       // Einsatz: ab hier zählt die Looplänge
      this.emitState();
    }

    /**
     * Eingang und Wiedergabe derselben Zeitachsen-Position an die Klangerkennung geben. Mit Echo-Vorhersage
     * bekommt der Rest-Kanal (detR) zusätzlich Eingang − Vorhersage – nicht beim Mithören (dann steckt der
     * Eingang selbst in der Wiedergabe) und nur, solange die Vorhersage mit der Zeit Schritt hält.
     */
    feedDetect(fEnd) {
      const d = this.det, dR = this.detR, pr = this.pred, rtl = this.rtl, D = this.lim.D, HM = this.HM, hist = this.hist, oh = this.ohist;
      const top = fEnd - rtl;
      let x = this.dx;
      if (x > top || x < top - 65536) x = top;           // nach Sprüngen (z. B. neue Latenz) neu ansetzen
      const useP = pr.on && this.monT === 0 && this.mon === 0 && fEnd - this.monLast > (this.sr >> 2) && pr.ready >= fEnd - (this.sr >> 4);
      if (useP !== this.useP) { this.useP = useP; dR.forget(useP ? this.cRprior : Infinity); this.pg = 1; this.pgS = this.pgP = this.pgW = 0; this.pFrom = d.nb + 1; }
      const avail = useP && pr.ready - rtl < top ? pr.ready - rtl : top;
      // Ist die Verzögerung bekannt (Messung oder Echo-Analyse), liegt die Schwelle eng am Echo
      const known = this.eT !== null || this.calOk;
      const lag = this.eT !== null ? D + this.eT - rtl : 0;
      const la = known ? this.LA2 - lag : Math.max(0, Math.min(this.LA, rtl - D));
      d.win = known ? d.winShort : d.winLong;
      // Andere Vergleichsgrundlage (Fenster, Vorausschau): Die gelernte Kopplung passt nicht mehr
      const key = 2 * la + (known ? 1 : 0);
      if (key !== this.detKey) {
        // Neu lernen; bis dahin gilt der bisherige Wert – nach einem Wechsel des Haltefensters (±40 → ±8 ms ist die
        // Hüllkurve kleiner, der Quotient also größer) vorsichtshalber 6 dB höher. Nie zurück auf den Standardwert.
        const flip = (this.detKey & 1) !== (key & 1) && this.detKey >= 0, k = flip ? 4 : 1;
        this.detKey = key;
        d.forget(d.cLo() * k); dR.forget(dR.cLo() * k);
      }
      const b0 = d.b0, b1 = d.b1, a1 = d.a1, a2 = d.a2, B = d.B, ep = pr.ep;
      let g = useP ? (this.pg * this.ig) / pr.ig : 0;
      let s1 = d.s1, s2 = d.s2, u1 = d.u1, u2 = d.u2, ei = d.ei, er = d.er, k = d.k;
      let v1 = this.pv1, v2 = this.pv2, eR = this.peR, cx = this.pcx, pp = this.ppp;
      for (; x < avail; x++) {
        const P = x + rtl;
        const s = hist[P & HM] + 1e-20;                  // winziger Gleichanteil: keine Denormals im Filter
        const y = b0 * s + s1; s1 = b1 * s - a1 * y + s2; s2 = b0 * s - a2 * y;
        if (useP) {
          const e = ep[P & HM] + 1e-20;
          const q = b0 * e + v1; v1 = b1 * e - a1 * q + v2; v2 = b0 * e - a2 * q;
          const t = y - g * q;
          eR += t * t; cx += y * q; pp += q * q;
        }
        const ri = x + D + la;
        const r = (ri < fEnd ? oh[ri & HM] : 0) + 1e-20;
        const z = b0 * r + u1; u1 = b1 * r - a1 * z + u2; u2 = b0 * r - a2 * z;
        ei += y * y; er += z * z;
        if (++k === B) {
          const xs = x + 1 - B, renv = d.close(xs, ei / B, er / B);
          if (useP) {
            // Rest ohne den Anteil, den schon eine andere Lautstärke des Echos erklärt (Projektion auf die Vorhersage,
            // Faktor 0…4): Springt die Lautstärke (Tasten am Handy), bleibt der Rest klein – neuer Klang dagegen
            // hängt kaum mit der Vorhersage zusammen und bleibt fast ganz erhalten.
            let G = pp > 1e-20 ? cx / pp : 0;
            G = G < 0 ? 0 : G > 4 ? 4 : G;
            const eo = ei - G * (2 * cx - G * pp);
            dR.add(xs, (eo > 0 ? eo : 0) / B, renv);
            this.trackGain(cx, pp, eR);
            g = (this.pg * this.ig) / pr.ig;
          } else dR.add(xs, ei / B, renv);
          ei = 0; er = 0; k = 0; eR = 0; cx = 0; pp = 0;
        }
      }
      d.s1 = s1; d.s2 = s2; d.u1 = u1; d.u2 = u2; d.ei = ei; d.er = er; d.k = k;
      this.pv1 = v1; this.pv2 = v2; this.peR = eR; this.pcx = cx; this.ppp = pp;
      this.dx = x;
    }

    /**
     * Lautstärke des vorhergesagten Echos nachführen (Lautstärketasten, Filter etwas zu laut/leise):
     * Verhältnis Eingang·Vorhersage / Vorhersage², über ~0,5 s geglättet. Blöcke, in denen der Rest die
     * Vorhersage übertrifft (eigenes Spiel), zählen kaum.
     */
    trackGain(cx, pp, eR) {
      if (!(pp > 1e-14)) return;                         // kaum Wiedergabe: nichts zu lernen
      const ge = this.pg * this.pg * pp, w = ge / (ge + eR), L = this.pgL;
      this.pgS = L * this.pgS + w * cx; this.pgP = L * this.pgP + w * pp; this.pgW = L * this.pgW + w;
      if (this.pgW >= 10 && this.pgP > 0) {
        const v = this.pgS / this.pgP;
        this.pg = v < 0.25 ? 0.25 : v > 4 ? 4 : v;
      }
    }

    /** Filter des Wegs Lautsprecher → Mikrofon für die Klangerkennung übernehmen (Antwort auf 'echo'/'esnap'). */
    setFir(m) {
      const h = m.h, delta = Math.round(+m.rtl - this.lim.D + +m.d);
      if (!(h instanceof Float32Array) || h.length < 64 || h.length > 32768 || !(+m.ig > 0)) return;
      if (!(delta >= 0 && delta < this.sr)) return;
      for (let i = 0; i < h.length; i++) if (!Number.isFinite(h[i])) return;
      // Rest neu lernen. Bis dahin gilt der bisherige Wert (ein Nachfolger ist mindestens so gut wie sein Vorgänger),
      // beim ersten Filter eine vorsichtige Schätzung aus der gemessenen Unterdrückung (erle) mit 6 dB Reserve.
      const cR = this.pred.on ? this.detR.cLo() : Infinity;
      const cd = this.det.cLo(), c0 = cd < Infinity ? cd : C_DEF;
      const est = +m.erle > 0 && c0 > 0 ? (4 * c0) / Math.pow(10, Math.min(40, +m.erle) / 10) : Infinity;
      this.cRprior = cR < Infinity ? cR : est;
      this.detR.forget(this.cRprior);
      this.pred.set(h, delta, +m.ig);
      if (m.mix != null) { this.snapMix = +m.mix; this.snapLen = Math.max(0, +m.len || 0); }
      else this.snapLen = 0;
    }

    /**
     * Zusammensetzung der Wiedergabe (Schichten, Stand, stumm, EQ, laufende Aufnahmen): Änderung → mixAt. Die leere
     * Schicht einer wartenden Aufnahme zählt nicht – sie klingt nicht.
     */
    trackMix() {
      let sig = this.meqv * 1009, eq = this.meqv;    // Klangfarbe (EQ) gehört dazu: Die Echo-Vorhersage lernt nach
      for (const o of this.ops) if (!o.arm) sig += 100003 + (o.layer ? o.layer.id : 0);
      for (const t of this.tracks) {
        for (const ly of t.layers) {
          if (this.open && this.open.arm && this.open.layer === ly) continue;
          sig += 7919 + ly.id * 131 + ly.ver * 31 + ly.eqv * 977 + (ly.muted ? 7 : 0) + (ly.hold ? 3 : 0);
          eq += ly.eqv * 131;                           // nur EQ-Änderungen (neue Schichten wie bisher)
        }
      }
      if (sig !== this.mixSig) { this.mixSig = sig; this.mixAt = this.f; this.detR.forget(true); }
      if (eq !== this.eqSig) { if (this.eqSig || eq) this.eqAt = this.f; this.eqSig = eq; }
    }

    /**
     * Filter für die Echo-Vorhersage aus dem aktuellen Mix nachlernen: Das Filter einer Echo-Analyse kennt nur die
     * Klangfarben der Wiedergabe während jener Aufnahme – neue Schichten sagt es schlechter voraus. Läuft der Mix
     * seit ≥ 2,5 s unverändert, werden bis zu 6 s Mikrofon und Wiedergabe für eine Schätzung im Hauptthread
     * gesichert (Job 'snap' → Nachricht 'esnap', Antwort 'efir'). Auch die erste Schätzung vor dem ersten Overdub.
     */
    maybeSnap() {
      if (this.esnap || !this.echoOn || !this.playing || this.f < this.snapNext) return;
      const sr = this.sr, f = this.f, rtl = this.rtl;
      // Eine ganze Runde (alle Klangfarben des Loops), höchstens 10 s; ganz ohne Filter reichen erst einmal 2,5 s
      const full = Math.min(Math.round(10 * sr), Math.max(Math.round(2.5 * sr), this.L + Math.round(0.25 * sr)));
      const known = this.pred.on && this.snapMix >= this.mixAt;          // Filter stammt schon aus diesem Mix
      if (known && this.snapLen >= full) return;
      if (this.monT > 0 || this.mon > 0) return;
      for (const o of this.ops) if (!o.arm) return;                     // nicht während einer Aufnahme
      const xe = Math.min(f - rtl, f - this.lim.D);
      // Erst ab der letzten Änderung des Mixes (davor lief womöglich eine Aufnahme mit eigenem Spiel – das wäre mit
      // der Wiedergabe musikalisch verwandt und verfälschte die Schätzung). Zuerst rasch (2,5 s), dann eine ganze Runde.
      const xs = Math.max(xe - full, f - this.H + Math.round(0.5 * sr), this.playX, this.monLast, this.micLast, this.mixAt,
        this.resetAt, this.igAt + Math.round(0.03 * sr));
      const fresh = xe - xs;
      if (fresh < (known ? full : Math.round(2.5 * sr))) return;
      const n = xe - xs;
      this.esnap = { mic: new Float32Array(n), ref: new Float32Array(n), n, done: 0, xs, rtl, ig: this.igT, mix: this.mixAt, fresh, gen: this.gen };
      this.jobs.push({ kind: 'snap', snap: this.esnap });
      this.snapNext = f + Math.round(3 * sr);
    }

    snapStep(j, budget) {
      const p = j.snap, H = this.H, HM = this.HM, rtl = p.rtl, D = this.lim.D;
      if (this.esnap !== p) return true;
      while (budget > 0 && p.done < p.n) {
        const x = p.xs + p.done, a = (x + rtl) & HM, b = (x + D) & HM;
        const m = Math.min(budget, p.n - p.done, H - a, H - b);
        p.mic.set(this.hist.subarray(a, a + m), p.done);
        p.ref.set(this.ohist.subarray(b, b + m), p.done);
        p.done += m; budget -= m;
      }
      if (p.done < p.n) return false;
      this.esnap = null;
      this.post({ type: 'esnap', pm: p.mic, pr: p.ref, sr: this.sr, rtl, ig: p.ig, mix: p.mix, len: p.fresh, gen: p.gen }, [p.mic.buffer, p.ref.buffer]);
      return true;
    }

    /**
     * Beendet eine offene Aufnahme/Overdub an Zeitachsen-Position x. exact: nicht auf das
     * Rundenende vorziehen (Stopp, App verlassen) – dann wird nichts mehr nachaufgenommen.
     */
    close(op, x, exact) {
      if (this.open === op) this.open = null;
      const t = op.t, XF = this.XF;
      if (op.arm) { this.disarm(op); return false; }   // wartete noch auf Klang: abbrechen
      if (op.k === 'dub') {
        const len = t.len, ly = op.layer;
        t.state = 'play';
        if (op.mode === 'replace') {
          const k = Math.max(0, Math.floor((x - op.x0) / len)), ps = op.x0 + k * len;
          if (k >= 1 && x - ps <= this.revertN(t) && op.nx - ps <= op.bak.length) { this.revert(op, ps, k); return true; }
          if (!exact && ps + len - x <= this.snapN(t)) x = ps + len;  // kurz vor Rundenende: Runde fertig aufnehmen
        } else if (x > op.end || (!exact && op.end - x <= this.snapN(t))) x = op.end; // höchstens eine Runde
        op.x1 = Math.max(x, op.nx) + XF;
        if (op.lin && op.x1 > op.end) op.x1 = Math.max(op.end, op.nx);  // ohne Loop: Ausblende vor dem Ende (add)
        if (ly && ly.hold) ly.until = op.x1 - XF;                       // Ersatz-Runde bleibt bis zu ihrem Ende stumm
        return true;
      }
      if (op.first) {
        // Erster Loop: definiert die Grundlänge – gezählt ab dem Einsatz (xon), damit der Vorlauf
        // vor dem ersten Ton den Loop nicht verlängert. Der Rest der Latenz-Verzögerung wird
        // nachträglich eingesammelt, dazu ein kurzer Nachlauf für die nahtlose Loop-Blende.
        const L = x - op.xon;
        if (L < this.minFirst) { this.cancel(op); this.event('short', t.i); return false; }
        // Mit Loop läuft er sofort nahtlos weiter; ohne Loop steht die Wiedergabe danach am Anfang
        this.L = L; this.origin = op.x0; this.playing = this.loop; this.playX = this.f;
        this.pos = 0; this.seekTo = null; this.endX = null; this.segX = op.x0;
        const ly = this.newLayer(L);
        ly.full = true;
        t.layers = [ly]; t.redo = []; t.len = L; t.state = 'play'; t.g = 0;
        op.buf = ly.buf; op.layer = ly; op.tail = new Float32Array(XF); op.org = op.x0; op.x1 = op.x0 + L + XF;
        this.startFill(op, 0);
        return true;
      }
      this.cancel(op);                                  // (kann nicht vorkommen: es gibt nur den einen Loop)
      return false;
    }

    /**
     * Setzt das bisher Aufgenommene portionsweise in den Schichtpuffer ein – beginnend an der
     * Abspielposition, damit die Wiedergabe stets fertige Daten liest. Die Aufnahme selbst
     * wartet so lange und holt den Rest danach aus der Eingangs-Historie.
     */
    startFill(op, off) {
      const tape = op.tape, b = op.buf, len = b.length, n1 = Math.min(tape.n, len);
      op.tape = null;
      const rtape = op.refTape;
      op.refTape = null;
      if (rtape) op.ref = new Float32Array(len);
      const p0 = this.playing ? mod(this.f - this.origin, len) : this.pos;
      let start = mod(p0 - off, len);
      if (start >= n1) start = 0;
      const j = { kind: 'fill', t: op.t, buf: b, op, tape, rtape, off, n1, len, start, done: 0 };
      op.fill = j;
      this.jobs.push(j);
    }

    cancel(op) {
      this.drop(op);
      op.t.state = op.t.layers.length ? 'play' : 'empty';
      this.maybeReset();
    }

    drop(op) {
      const i = this.ops.indexOf(op);
      if (i >= 0) this.ops.splice(i, 1);
      if (this.open === op) this.open = null;
      if (op.layer) op.layer.hold = false;
      if (op.pre && op.pre.done < op.pre.n) op.pre = null;      // halb kopierter Vorlauf ist wertlos
    }

    /**
     * Vorlauf sichern: Mikrofon und Wiedergabe der letzten Sekunden vor dem Aufnahmebeginn – auf
     * derselben Zeitachse wie die Aufnahme. Darin klingt meist nur der Loop aus dem Lautsprecher:
     * ideal, um den Weg Lautsprecher → Mikrofon zu messen. Kopiert wird portionsweise (Job 'pre'),
     * die ältesten Daten zuerst, lange bevor die Historie sie überschreibt.
     */
    startPre(op) {
      const D = this.lim.D, rtl = op.rtl, f = this.f;
      const xe = Math.min(op.x0, f - rtl, f - D);                  // jüngste Position mit Mikrofon und Wiedergabe
      const xs = Math.max(xe - this.preN, f - this.H + Math.round(0.5 * this.sr), this.playX, this.monLast, this.micLast,
        this.resetAt, this.igAt + Math.round(0.03 * this.sr));
      const n = xe - xs;
      op.pre = null;
      if (!(n >= this.sr)) return;
      op.pre = { mic: new Float32Array(n), ref: new Float32Array(n), n, done: 0, xs, pc: xe === op.x0 };
      this.jobs.push({ kind: 'pre', op, pre: op.pre });
    }

    preStep(j, budget) {
      const p = j.pre, H = this.H, HM = this.HM, rtl = j.op.rtl, D = this.lim.D;
      if (j.op.pre !== p) return true;
      while (budget > 0 && p.done < p.n) {
        const x = p.xs + p.done, a = (x + rtl) & HM, b = (x + D) & HM;
        const m = Math.min(budget, p.n - p.done, H - a, H - b);
        p.mic.set(this.hist.subarray(a, a + m), p.done);
        p.ref.set(this.ohist.subarray(b, b + m), p.done);
        p.done += m; budget -= m;
      }
      return p.done >= p.n;
    }

    /** Ohne jeden Inhalt gibt es auch keine Grundlänge mehr. */
    maybeReset() {
      if (this.open || this.tracks.some((x) => x.layers.length)) return;
      this.L = 0; this.playing = false; this.ops.length = 0;
      this.pos = 0; this.seekTo = null; this.endX = null;
    }

    /** Schreibt verfügbare Eingangssamples einer Aufnahme in ihr Ziel. */
    runOp(op, fEnd, f) {
      const t = op.t;
      if (this.monT > 0 || this.mon > 0) op.echoOk = false; // mit Mithören wäre das Mikrofon Teil der Wiedergabe
      if (op.layer && t.layers.indexOf(op.layer) < 0) { this.drop(op); return; } // Schicht entfernt
      if (op.arm) { this.scan(op); if (op.arm) return; }                         // wartet auf den ersten Ton
      if (op.fill) return;                                                       // Einsetzen läuft noch
      const rtl = op.rtl, hist = this.hist, HM = this.HM, ohist = this.ohist, D = this.lim.D;
      const avail = fEnd - rtl;
      const oldest = fEnd - this.H + 1024 - rtl;
      if (op.nx < oldest) {
        // Nur nach sehr langen Aussetzern: fehlende Daten als Stille behandeln
        if (op.tape) { while (op.nx < oldest) { op.tape.push(0); op.nx++; } }
        else op.nx = oldest;
      }
      if (op.end < Infinity && this.open === op && avail >= op.end) {
        // Eine volle Runde ist aufgenommen: Schicht automatisch beenden
        this.close(op, op.end);
        t.endAt = op.end;
        this.emitState();
      }
      const end = op.x1 < avail ? op.x1 : avail;
      let x = op.nx;
      if (x < end) {
        if (op.tape) {
          const maxEnd = op.x0 + this.maxLen;
          const lim = end < maxEnd ? end : maxEnd;
          const tape = op.tape, rt = op.refTape;
          for (; x < lim; x++) {
            tape.push(hist[(x + rtl) & HM]);
            if (rt) rt.push(x + D < f ? ohist[(x + D) & HM] : 0);
          }
          op.nx = x;
          if (x >= maxEnd && this.open === op) {
            this.close(op, maxEnd);
            this.event('max', t.i);
            this.emitState();
          }
          return;
        }
        if (op.first) {
          const b = op.buf, L = b.length, tail = op.tail, XF = tail.length;
          for (; x < end; x++) {
            const i = x - op.x0, s = hist[(x + rtl) & HM];
            if (i < L) b[i] = s; else if (i - L < XF) tail[i - L] = s;
          }
        } else {
          for (; x < end; x++) this.add(op, x, hist[(x + rtl) & HM], x + D < f ? ohist[(x + D) & HM] : 0);
        }
        op.nx = x;
      }
      if (op.nx >= op.x1) this.finish(op);
    }

    /**
     * Schreibt ein Sample in die Schicht der Aufnahme. Erste Runde: dazumischen (mit Ein-/Ausblende).
     * Weitere Runden („Neu aufnehmen“): ersetzen; der überschriebene Rundenanfang wird gesichert.
     * Die mitgeschriebene Wiedergabe (ref) wird exakt gleich behandelt.
     */
    add(op, x, s, r) {
      const b = op.buf, len = b.length, XF = this.XF, ref = op.ref;
      const p = mod(x - op.org, len);
      let g = 1;
      const di = x - op.x0;
      if (op.x1 !== Infinity) { const de = op.x1 - x; if (de < XF) g = de / XF; }
      if (op.lin) { const de = op.end - x; if (de < XF) { const v = de > 0 ? de / XF : 0; if (v < g) g = v; } } // vor dem Ende
      let v;
      if (op.rv !== null && x >= op.rv) {
        // Naht zur wiederhergestellten Runde: Fortsetzung blendet in deren Anfang über
        const j = x - op.rv, w = j / XF, early = j < op.rvDone;
        const kb = early ? op.bak[j] : b[p];
        v = (op.rk === 1 ? kb : kb * w) + s * (1 - w);
        if (ref) { const kr = early ? op.bakR[j] : ref[p]; ref[p] = (op.rk === 1 ? kr : kr * w) + r * (1 - w); }
      } else if (di < len || op.mode !== 'replace') {
        if (di < XF) g *= di / XF;
        v = b[p] + s * g;
        if (ref) ref[p] += r * g;
      } else {
        const j = di % len;
        let old = b[p], oldR = ref ? ref[p] : 0;
        if (j < op.bak.length) { op.bak[j] = old; if (ref) op.bakR[j] = oldR; }
        if (di < len + XF) { const u = j > 0 ? XF / j : 0; old *= u; oldR *= u; } // Runde 0 war hier eingeblendet
        v = old + (s - old) * g;
        if (ref) ref[p] = oldR + (r - oldR) * g;
      }
      b[p] = v;
      const ly = op.layer;
      const bin = (p * BINS / len) | 0;
      const av = v < 0 ? -v : v;
      if (av > ly.peaks[bin]) { ly.peaks[bin] = av; ly.pdirty = true; }
    }

    finish(op) {
      this.drop(op);
      const t = op.t, ly = op.layer;
      if (ly) ly.hold = false;
      if (op.k === 'rec' && op.first && op.tail && ly) {
        // Nahtlose Loop-Blende: Nachlauf (Fortsetzung des Endes) in den Anfang überblenden – als Differenz gespeichert und
        // nur mit Loop angewandt (syncSeam). Ohne Loop beginnt die Aufnahme so, wie sie aufgenommen wurde.
        const b = op.buf, tail = op.tail, XF = tail.length, n = Math.min(XF, b.length), d = new Float32Array(n);
        for (let j = 0; j < n; j++) {
          const a = ((j + 0.5) / XF) * (Math.PI / 2);
          d[j] = tail[j] * Math.cos(a) + b[j] * (Math.sin(a) - 1);
        }
        ly.seam = d; ly.seamOn = false;
        this.syncSeam(this.mix.length);
      }
      if (ly && t.layers.indexOf(ly) >= 0) {
        if (op.first || op.mode === 'replace') this.queuePeaks(t, ly); else this.sendPeaks(t, ly);
        if (op.ref && op.echoOk && this.echoOn && !op.first) {
          const len = ly.buf.length, la = Math.max(0, Math.min(this.LA, op.rtl - this.lim.D));
          const pre = op.pre && op.pre.done >= op.pre.n ? op.pre : null;
          this.jobs.push({ kind: 'echo', t, ly, src: ly.buf, dst: new Float32Array(len), ref: op.ref, pos0: mod(op.x0 - op.org, len), n: op.nx - op.x0, ver: ly.ver, ig: op.ig, la, rtl: op.rtl, xf: this.XF, pre, gen: this.gen, lin: !!op.lin, done: 0 });
        }
      }
      op.ref = null; op.bak = null; op.bakR = null; op.pre = null;
      this.emitState();
    }

    /**
     * „Neu aufnehmen“: Stopp kurz nach Rundenbeginn verwirft die angefangene Runde k und stellt
     * Runde k−1 wieder her. Die ersten XF Samples von Runde k (Fortsetzung des Spiels) blenden
     * in den Anfang von Runde k−1 über – wie die Naht eines Loops.
     */
    revert(op, ps, k) {
      const b = op.buf, len = b.length, ref = op.ref, bak = op.bak, bakR = op.bakR, XF = this.XF;
      const p0 = mod(ps - op.org, len), done = Math.max(0, op.nx - ps);
      for (let j = 0; j < done; j++) {
        const p = (p0 + j) % len;
        if (j < XF) {
          const w = j / XF;
          b[p] = (k === 1 ? bak[j] : bak[j] * w) + b[p] * (1 - w);
          if (ref) ref[p] = (k === 1 ? bakR[j] : bakR[j] * w) + ref[p] * (1 - w);
        } else {
          b[p] = bak[j];
          if (ref) ref[p] = bakR[j];
        }
      }
      op.rv = ps; op.rk = k; op.rvDone = done;
      op.x1 = Math.max(op.nx, ps + XF);
      if (op.layer) op.layer.hold = false;
    }

    /** Bereinigte Schicht vom Hauptthread übernehmen – mit kurzer Überblendung an der Abspielposition. */
    echoFix(ti, m) {
      const t = this.tracks[ti];
      if (!t || !(m.buf instanceof Float32Array)) return;
      const lt = this.ltrash && this.ltrash.t === t && this.ltrash.ly.id === m.id ? this.ltrash.ly : null;
      const ly = t.layers.find((l) => l.id === m.id) || t.redo.find((l) => l.id === m.id) || lt;
      if (!ly || ly.ver !== m.ver || ly.merging || m.buf.length !== ly.buf.length) return;
      ly.next = m.buf; ly.xf = 0;
      if (t.layers.indexOf(ly) < 0 && t.fading.indexOf(ly) < 0) this.swapNow(ly);
    }

    swapNow(ly) { ly.buf = ly.next; ly.next = null; ly.xf = 0; ly.ver++; ly.fixed = true; }

    /** Beendet einen Overdub sofort – mit kurzer nachträglicher Ausblende statt hartem Schnitt. */
    cut(op) {
      if (op.k === 'dub' && op.mode === 'replace' && op.nx - op.x0 > op.t.len) {
        // In einer Ersatz-Runde: Neue Runde endet an der Schreibposition, dahinter liegt die vorige.
        // Beide Seiten blenden kurz auf null – eine Lücke von wenigen ms statt eines Knacks.
        const XF = this.XF, b = op.buf, len = b.length, ref = op.ref;
        for (let j = 1; j <= XF; j++) {
          const g = (j - 1) / XF, pa = mod(op.nx - j - op.org, len), pb = mod(op.nx + j - 1 - op.org, len);
          b[pa] *= g; b[pb] *= g;
          if (ref) { ref[pa] *= g; ref[pb] *= g; }
        }
      } else if (op.k === 'dub' && op.nx > op.x0) {
        const XF = this.XF, b = op.buf, len = b.length, hist = this.hist, HM = this.HM;
        for (let x = Math.max(op.x0, op.nx - XF); x < op.nx; x++) {
          const di = x - op.x0, gin = di < XF ? di / XF : 1;
          if (op.mode === 'replace' && di >= len) continue;
          let gout = 1;
          if (op.x1 !== Infinity) { const de = op.x1 - x; if (de < XF) gout = de / XF; }
          const gnew = Math.min(gout, (op.nx - x) / XF);
          if (gnew < gout) b[mod(x - op.org, len)] -= hist[(x + op.rtl) & HM] * gin * (gout - gnew);
        }
      }
      op.x1 = op.nx;
      this.finish(op);
    }

    // ───────────────────────── Bearbeiten ─────────────────────────
    finishOpsOf(t) {
      for (const o of this.ops.slice()) {
        if (o.t !== t) continue;
        if (o.arm) this.disarm(o); else if (o.tape) this.cancel(o); else this.cut(o);
      }
    }

    /** Letzte Schicht entfernen (sofort, mit kurzer Ausblende). Ohne Overdubs: alles löschen. */
    undo(ti) {
      const t = this.tracks[ti];
      if (!t) return;
      t.endAt = null;
      const o = this.open;
      if (o && o.t === t && o.arm) { this.disarm(o); this.emitState(); return; } // Warten abbrechen
      if (!t.layers.length) {
        if (this.open && this.open.t === t) { this.cancel(this.open); this.emitState(); }
        return;
      }
      this.finishOpsOf(t);
      this.flush(t);
      if (t.layers.length <= 1) { this.clearAll(); this.event('cleared', ti); return; }
      const ly = t.layers.pop();
      t.redo.push(ly);
      t.fading.push(ly);
      this.emitState();
      this.event('undone', ti);
    }

    redo(ti) {
      const t = this.tracks[ti];
      if (!t || !t.layers.length || !t.redo.length) return;
      t.endAt = null;
      this.finishOpsOf(t);
      this.flush(t);
      const ly = t.redo.pop();
      const fi = t.fading.indexOf(ly);
      if (fi >= 0) t.fading.splice(fi, 1); else { ly.g = 0; if (ly.eq) ly.eq.settle(); }
      t.layers.push(ly);
      this.backPeaks(t, ly);
      this.emitState();
    }

    /**
     * Eine beliebige Schicht entfernen (kurze Ausblende, wie „Letzte Spur weg“). Nicht während einer Aufnahme. Die
     * Schicht bleibt bis „dropTrash“ (Meldung weg) bzw. zur nächsten Entfernung für „Rückgängig“ (undelLayer)
     * erhalten. Die letzte verbliebene Schicht: wie „Alles löschen“.
     */
    delLayer(ti, id) {
      const t = this.tracks[ti];
      if (!t || this.open || !t.layers.some((l) => l.id === id)) return;
      t.endAt = null;
      this.flush(t);                                  // Einsetzen und Zusammenführen erst abschließen
      const k = t.layers.findIndex((l) => l.id === id);
      if (k < 0) return;                              // beim Zusammenführen in einer anderen aufgegangen
      if (t.layers.length <= 1) { this.clearAll(); this.event('cleared', ti); return; }
      const ly = t.layers[k];
      // Nur eine eben beendete Aufnahme dieser Schicht endet hier (mit Ausblende); andere Spuren sammeln ihren
      // Nachlauf weiter ein
      for (const o of this.ops.slice()) if (o.layer === ly) this.cut(o);
      t.layers.splice(k, 1);
      t.fading.push(ly);
      this.ltrash = { t, ly, k };
      this.emitState();
      this.event('deleted', ti);
    }

    /**
     * Die zuletzt entfernte Schicht an ihren Platz zurückholen. Eine laufende Aufnahme läuft weiter (sie schreibt in
     * ihre eigene Schicht). Wurde die Schicht inzwischen für Speicher verworfen: Meldung statt stillem Nichts.
     */
    undelLayer() {
      const tr = this.ltrash;
      this.ltrash = null;
      if (!tr) { this.event('restoreFail', 0); return; }
      const t = tr.t, ly = tr.ly;
      if (!t.layers.length || ly.buf.length !== t.len) { this.event('restoreFail', t.i); return; }
      this.flush(t);
      const fi = t.fading.indexOf(ly);
      if (fi >= 0) t.fading.splice(fi, 1); else { ly.g = 0; if (ly.eq) ly.eq.settle(); }
      t.layers.splice(Math.min(tr.k, t.layers.length), 0, ly);
      this.backPeaks(t, ly);
      this.emitState();
    }

    /**
     * Eine zurückgeholte Schicht zeigt sofort ihre Wellenform; wurde deren Berechnung verworfen, während die Schicht
     * fehlte (z. B. nach der Echo-Bereinigung), wird sie neu berechnet.
     */
    backPeaks(t, ly) {
      this.sendPeaks(t, ly);
      if (ly.pstale) this.queuePeaks(t, ly);
    }

    snap(t) {
      return { layers: t.layers, redo: t.redo, len: t.len };
    }

    apply(t, d) {
      t.layers = d.layers; t.redo = d.redo; t.len = d.len;
      t.fading = t.fading.filter((ly) => d.layers.indexOf(ly) < 0);
      for (const ly of t.layers) { ly.hold = false; if (ly.eq) ly.eq.settle(); }
      t.state = 'play'; t.g = 0; t.endAt = null;
      for (const ly of t.layers) this.backPeaks(t, ly);
    }

    /** Alles löschen – die Schichten blenden kurz aus statt hart abzubrechen; „Rückgängig“ holt sie zurück. */
    clearAll() {
      this.flush(null);
      for (const t of this.tracks) this.finishOpsOf(t);
      const any = this.tracks.some((t) => t.layers.length);
      this.ops.length = 0; this.open = null;
      this.ltrash = null;                             // eine einzeln entfernte Spur kommt nicht in ein leeres Projekt zurück
      for (const j of this.jobs) if (j.kind === 'peaks') j.ly.pstale = true;
      this.jobs = this.jobs.filter((j) => j.kind === 'export');
      this.esnap = null;
      if (any) {
        const pos = this.seekTo !== null ? this.seekTo : this.playing ? this.posAt(this.f) : this.pos;
        this.trash = { d: this.tracks.map((t) => (t.layers.length ? this.snap(t) : null)), L: this.L, playing: this.playing, pos };
      }
      for (const t of this.tracks) { for (const ly of t.layers) t.fading.push(ly); t.reset(); }
      this.L = 0; this.playing = false; this.pos = 0; this.seekTo = null; this.endX = null; this.tapQ = null;
      this.emitState();
    }

    restore() {
      const tr = this.trash;
      this.trash = null;
      if (!tr) return;
      if (this.tracks.some((t) => t.layers.length) || this.ops.length) { this.event('restoreFail', 0); return; }
      this.L = tr.L;
      tr.d.forEach((d, i) => { if (d) this.apply(this.tracks[i], d); });
      this.pos = tr.pos > 0 && tr.pos < tr.L ? tr.pos : 0;
      if (tr.playing) this.startTransport(this.pos);
      this.emitState();
    }

    // ───────────────────────── Speicher ─────────────────────────
    memUsed() {
      let s = 0;
      const count = (arr) => { for (const ly of arr) s += ly.buf.length; };
      for (const t of this.tracks) { count(t.layers); count(t.redo); }
      if (this.trash) for (const d of this.trash.d) if (d) { count(d.layers); count(d.redo); }
      if (this.ltrash) s += this.ltrash.ly.buf.length;
      for (const j of this.jobs) if (j.kind === 'merge') s -= j.b.buf.length; // wird gleich frei
      return s;
    }

    /**
     * Platz für eine neue Schicht schaffen: erst Wiederherstellbares verwerfen, dann die
     * ältesten hörbaren Schichten im Hintergrund zusammenführen.
     */
    ensureRoom(need) {
      if (this.memUsed() + need <= this.budget) return true;
      for (const t of this.tracks) t.redo.length = 0;
      this.trash = null; this.ltrash = null;
      let used = this.memUsed();
      this.fullEq = false;
      while (used + need > this.budget) {
        let best = null;
        for (const t of this.tracks) {
          for (let k = 0; k + 1 < t.layers.length; k++) {
            const a = t.layers[k], b = t.layers[k + 1];
            if (a.muted || b.muted || !(a.vol > 0) || !(b.vol > 0) || a.merging || b.merging || a.next || b.next) continue;
            if (this.ops.some((o) => o.layer === a || o.layer === b)) continue;
            // Nur gleich klingende EQs (dann ist die Summe dieselbe), und keiner gleitet gerade
            if (!eqSame(a.eqp, b.eqp) || (a.eq && !a.eq.steady()) || (b.eq && !b.eq.steady())) { this.fullEq = true; continue; }
            if (!best || t.layers.length > best.t.layers.length) best = { t, a, b };
            break;
          }
        }
        if (!best) break;
        this.startMerge(best.t, best.a, best.b);
        used -= best.b.buf.length;
      }
      return used + need <= this.budget;
    }

    startMerge(t, a, b) {
      a.merging = b.merging = true;
      const start = this.L ? mod(this.f - this.origin, a.buf.length) : 0;
      this.jobs.push({ kind: 'merge', t, a, b, r: b.vol / a.vol, start, done: 0 }); // r: b klingt in a gleich laut
      this.event('merged', t.i);
    }

    // ───────────────────────── Hintergrund-Aufträge (portionsweise) ─────────────────────────
    runJobs(all) {
      for (let k = 0; k < this.jobs.length; k++) {
        const j = this.jobs[k];
        if (this.stepJob(j, all)) k = this.unjob(j, k);
      }
    }

    /** Erledigten Auftrag entfernen – nach Identität: queuePeaks kann davor liegende Aufträge entfernt haben. */
    unjob(j, k) {
      const i = this.jobs.indexOf(j);
      if (i < 0) return k - 1;
      this.jobs.splice(i, 1);
      return i - 1;
    }

    /** Laufende Einsetz- und Zusammenführ-Aufträge sofort abschließen (selten nötig). */
    flush(t) {
      for (let k = 0; k < this.jobs.length; k++) {
        const j = this.jobs[k];
        if ((j.kind === 'fill' || j.kind === 'merge') && (!t || j.t === t)) { this.stepJob(j, true); k = this.unjob(j, k); }
      }
    }

    stepJob(j, all) {
      if (j.kind === 'fill') return this.fillStep(j, all ? Infinity : JOB_COPY);
      if (j.kind === 'merge') return this.mergeStep(j, all ? Infinity : JOB_MERGE);
      if (j.kind === 'peaks') return this.peaksStep(j, all ? Infinity : JOB_PEAKS);
      if (j.kind === 'export') return this.exportStep(j, all ? Infinity : JOB_COPY);
      if (j.kind === 'echo') return this.echoStep(j, all ? Infinity : JOB_COPY);
      if (j.kind === 'pre') return this.preStep(j, all ? Infinity : JOB_COPY);
      if (j.kind === 'snap') return this.snapStep(j, all ? Infinity : JOB_COPY >> 2);
      return true;
    }

    fillStep(j, budget) {
      const b = j.buf, op = j.op, tape = j.tape;
      if (j.t.buf !== b) { op.fill = null; return true; }
      const n1 = j.n1, len = j.len;
      while (budget > 0 && j.done < n1) {
        let i = j.start + j.done;
        if (i >= n1) i -= n1;
        const p = (j.off + i) % len;
        const m = Math.min(n1 - i, len - p, n1 - j.done, budget);
        tape.copyTo(i, m, b, p);
        if (j.rtape && op.ref) j.rtape.copyTo(i, m, op.ref, p);
        j.done += m; budget -= m;
      }
      if (j.done < n1) return false;
      const XF = this.XF, n = tape.n;
      if (op.first) {
        if (n > len) tape.copyTo(len, Math.min(n - len, op.tail.length), op.tail, 0); // Nachlauf für die Loop-Blende
      } else {
        for (let k = 0; k < XF && k < n1; k++) b[(j.off + k) % len] *= k / XF;      // Einblende
        for (let k = len; k < n; k++) b[(j.off + k) % len] += tape.get(k);           // zu spät getippt: Überhang
        const ref = op.ref, rt = j.rtape;
        if (ref && rt) {
          for (let k = 0; k < XF && k < n1; k++) ref[(j.off + k) % len] *= k / XF;
          for (let k = len; k < n && k < rt.n; k++) ref[(j.off + k) % len] += rt.get(k);
        }
      }
      op.fill = null;
      this.queuePeaks(j.t, op.layer);
      return true;
    }

    /** Schicht b in Schicht a verschieben (Summe bleibt in jedem Moment gleich, auch mit Lautstärken), dann b entfernen. */
    mergeStep(j, budget) {
      const t = j.t, A = j.a, B = j.b;
      if (t.layers.indexOf(A) < 0 || t.layers.indexOf(B) < 0) { A.merging = B.merging = false; this.eqLater(A); this.eqLater(B); return true; }
      const a = A.buf, b = B.buf, len = a.length, r = j.r;
      while (budget > 0 && j.done < len) {
        let p = j.start + j.done;
        if (p >= len) p -= len;
        const m = Math.min(len - p, len - j.done, budget), e = p + m;
        for (let i = p; i < e; i++) a[i] += b[i] * r;
        b.fill(0, p, e);
        j.done += m; budget -= m;
      }
      if (j.done < len) return false;
      t.layers.splice(t.layers.indexOf(B), 1);
      A.full = A.full || B.full;
      // B klingt mit seinem EQ womöglich noch nach: Bei gleichem, eingeschwungenem EQ übernimmt A den Zustand
      // (nahtlos), sonst klingt B leer aus (Puffer ist jetzt null) und verschwindet danach von selbst.
      if (B.eq && !B.eq.idle) {
        if (A.eq && eqSame(A.eqp, B.eqp) && A.eq.steady() && B.eq.steady()) A.eq.absorb(B.eq);
        else { B.g = 0; t.fading.push(B); }
      }
      A.merging = B.merging = false;
      this.eqLater(A); B.eqWait = null;               // B gibt es nicht mehr
      A.ver++;
      this.queuePeaks(t, A);
      this.emitState();
      return true;
    }

    /** Während des Zusammenführens gemerkte EQ-Änderung jetzt anwenden. */
    eqLater(ly) { if (ly.eqWait) { const v = ly.eqWait; ly.eqWait = null; this.setLayerEq(ly, v); } }

    queuePeaks(t, ly) {
      ly.pstale = false;
      this.jobs = this.jobs.filter((j) => !(j.kind === 'peaks' && j.ly === ly));
      this.jobs.push({ kind: 'peaks', t, ly, buf: ly.buf, k: 0, acc: new Float32Array(BINS) });
    }

    peaksStep(j, budget) {
      const b = j.buf;
      if (j.t.layers.indexOf(j.ly) < 0) { j.ly.pstale = true; return true; } // kommt sie zurück: neu berechnen
      const len = b.length;
      while (budget > 0 && j.k < BINS) {
        const a = Math.floor((j.k * len) / BINS), e = Math.floor(((j.k + 1) * len) / BINS);
        let mx = 0;
        for (let i = a; i < e; i++) { const v = b[i]; const av = v < 0 ? -v : v; if (av > mx) mx = av; }
        j.acc[j.k++] = mx;
        budget -= e - a + 1;
      }
      if (j.k < BINS) return false;
      j.ly.peaks = j.acc;
      this.sendPeaks(j.t, j.ly);
      return true;
    }

    /** Schicht portionsweise kopieren und mit der Referenz an den Hauptthread schicken. */
    echoStep(j, budget) {
      const len = j.dst.length;
      if (j.ly.buf !== j.src || j.ly.ver !== j.ver) return true;
      while (budget > 0 && j.done < len) {
        const m = Math.min(budget, len - j.done);
        j.dst.set(j.src.subarray(j.done, j.done + m), j.done);
        j.done += m; budget -= m;
      }
      if (j.done < len) return false;
      const pre = j.pre, tr = [j.dst.buffer, j.ref.buffer];
      if (pre) tr.push(pre.mic.buffer, pre.ref.buffer);
      this.post({ type: 'echo', t: j.t.i, id: j.ly.id, ver: j.ver, buf: j.dst, ref: j.ref, pos0: j.pos0, n: j.n, sr: this.sr, ig: j.ig, la: j.la, rtl: j.rtl, xf: j.xf, pm: pre ? pre.mic : null, pr: pre ? pre.ref : null, pc: pre ? pre.pc : false, gen: j.gen, lin: j.lin }, tr);
      return true;
    }

    /** Hörbare Schichten (mit Lautstärke und EQ) portionsweise kopieren; gemischt wird im Hauptthread, mit dem Master-EQ. */
    exportData() {
      this.flush(null);
      const items = [], eqOf = (p) => (p && !eqFlat(p) ? p : null);
      for (const t of this.tracks) {
        for (const ly of t.layers) if (!ly.muted && ly.vol > 0) items.push({ vol: ly.vol, eq: eqOf(ly.eqp), src: ly.buf, dst: new Float32Array(ly.buf.length), done: 0 });
      }
      this.jobs.push({ kind: 'export', items, L: this.L, meq: eqOf(this.meqp) });
    }

    exportStep(j, budget) {
      for (const it of j.items) {
        const len = it.dst.length;
        while (budget > 0 && it.done < len) {
          const m = Math.min(budget, len - it.done);
          it.dst.set(it.src.subarray(it.done, it.done + m), it.done);
          it.done += m; budget -= m;
        }
        if (it.done < len) return false;
      }
      const transfer = j.items.map((it) => it.dst.buffer);
      this.post({ type: 'export', L: j.L, sr: this.sr, layers: j.items.map((it) => ({ buf: it.dst, vol: it.vol, eq: it.eq })), meq: j.meq }, transfer);
      return true;
    }

    // ───────────────────────── Audio-Verarbeitung ─────────────────────────
    process(inp, outL, outR, f, n) {
      const hist = this.hist, HM = this.HM, sm = this.sm, fEnd = f + n;
      this.f = f;

      // 1) Eingang → Historie (mit Verstärkung, Pegelmessung und weicher Begrenzung)
      let ig = this.ig, ipk = this.ipk, rpk = this.rpk, clips = this.clips, live = 0;
      const igT = this.igT;
      if (inp) {
        for (let i = 0; i < n; i++) {
          ig += (igT - ig) * sm;
          const raw = inp[i];
          const ar = raw < 0 ? -raw : raw;
          live += ar;
          if (ar > rpk) rpk = ar;
          let s = raw * ig;
          const as = s < 0 ? -s : s;
          if (as > ipk) ipk = as;
          if (as >= 0.98 || ar >= 0.999) clips++;
          if (as > CEIL) s = softClip(s);
          hist[(f + i) & HM] = s;
        }
      } else {
        for (let i = 0; i < n; i++) hist[(f + i) & HM] = 0;
        ig = igT;
      }
      if (live === 0) this.micLast = fEnd;          // kein Mikrofon (oder digitale Stille): taugt nicht zum Echo-Messen
      this.ig = ig; this.ipk = ipk; this.rpk = rpk; this.clips = clips;

      // 2) Portionsweise Aufträge (laufen der Abspielposition voraus)
      if (this.jobs.length) this.runJobs(false);

      // 3) Aufnahmen und Overdubs (mit Latenzausgleich aus der Historie)
      if (this.ops.length) {
        const ops = this.ops.slice();
        for (let k = 0; k < ops.length; k++) this.runOp(ops[k], fEnd, f);
      }

      // 4) Wiedergabe: alle Schichten, synchron zum gemeinsamen Ursprung, jede mit ihrer Lautstärke und ihrem EQ
      let mix = this.mix, tmp = this.tmp;
      if (mix.length < n) { mix = this.mix = new Float32Array(n); tmp = this.tmp = new Float32Array(n); this.ltmp = new Float32Array(n); }
      mix.fill(0, 0, n);
      if (this.loopWant !== this.loop) this.applyLoop();              // nach einer Aufnahme nachgeholt
      this.syncSeam(n);
      const playing = this.playing, origin = this.origin, seeking = this.seekTo !== null, XF = this.XF;
      // Ohne Loop (oder gerade am Ende angehalten): Die letzten XF Frames vor dem Ende blenden aus, danach Stille –
      // auch während die Wiedergabe nach dem Anhalten noch ausklingt
      const songEnd = this.L > 0 && (!this.loop || this.endX !== null) ? origin + this.L : Infinity;
      const tsm = seeking ? this.smSeek : sm;                         // vor einem Sprung schnell ausblenden
      for (let k = 0; k < this.ops.length; k++) {
        // „Neu aufnehmen“: Ab Runde 2 ist die Schicht stumm – man hört die vorige Runde nicht mit
        const op = this.ops[k], ly = op.layer;
        if (op.mode === 'replace' && !op.arm && ly && this.open === op && !ly.hold && fEnd > op.x0 + op.t.len) { ly.hold = true; ly.until = Infinity; }
      }
      for (let ti = 0; ti < NT; ti++) {
        const t = this.tracks[ti];
        const active = t.layers.length > 0;
        if (!active && !t.fading.length) { t.g = 0; continue; }
        const target = playing && active && t.state !== 'rec' && !seeking ? 1 : 0;
        let g = t.g;
        if (g === 0 && target === 0) {
          // Nichts klingt: Lautstärken und EQs springen auf ihr Ziel, Filter beginnen beim nächsten Start frisch
          for (const ly of t.layers) { if (ly.hold && f >= ly.until) ly.hold = false; ly.g = ly.muted || ly.hold ? 0 : ly.vol; if (ly.next) this.swapNow(ly); if (ly.eq) ly.eq.settle(); }
          for (const ly of t.fading) { if (ly.next) this.swapNow(ly); if (ly.eq) ly.eq.settle(); }
          t.fading.length = 0;
          for (const ly of t.layers) if (ly.fixed) { ly.fixed = false; this.queuePeaks(t, ly); }
          continue;
        }
        tmp.fill(0, 0, n);
        for (const ly of t.layers) {
          if (ly.hold && f >= ly.until) ly.hold = false;
          this.mixEq(ly, ly.muted || ly.hold ? 0 : ly.vol, tmp, f, n, origin);
        }
        for (let k = 0; k < t.fading.length; k++) {
          const ly = t.fading[k];
          this.mixEq(ly, 0, tmp, f, n, origin);
          if (ly.g === 0 && (!ly.eq || ly.eq.idle || ly.eq.quiet())) { t.fading.splice(k, 1); k--; } // EQ klingt erst aus
        }
        if (songEnd - XF < fEnd) {
          for (let i = 0; i < n; i++) {
            g += (target - g) * tsm;
            const r = songEnd - f - i, e = r >= XF ? 1 : r > 0 ? r / XF : 0;
            mix[i] += tmp[i] * g * e;
          }
        } else for (let i = 0; i < n; i++) { g += (target - g) * tsm; mix[i] += tmp[i] * g; }
        t.g = Math.abs(g - target) < 1e-5 ? target : g;
        for (const ly of t.layers) if (ly.fixed) { ly.fixed = false; this.queuePeaks(t, ly); }
      }
      // Sprung: sobald ausgeblendet, ab dem nächsten Block an der neuen Position weiter (erreicht die alte Position
      // währenddessen das Ende, bleibt es dort still – angehalten wird nicht, der Sprung gilt)
      if (seeking) {
        if (this.seekTo !== null && !this.audible()) {
          this.applySeek(fEnd);
          // Während des Sprungs getippt: Die neue Schicht beginnt jetzt, am neuen Ursprung
          const q = this.tapQ;
          this.tapQ = null;
          if (q && this.playing && !this.open && this.tracks[q.ti] && this.tracks[q.ti].layers.length) { this.startDub(this.tracks[q.ti], fEnd, q.ready); this.emitState(); }
        }
      }
      // Ohne Loop am Ende angekommen: anhalten, zurück auf den Anfang
      else if (this.playing && fEnd >= songEnd) this.endPlay(songEnd);

      // 4b) Master-EQ auf die Summe der Schichten – nicht auf Messtöne und Mithören
      const meq = this.meq;
      if (!meq.idle) {
        let any = false;
        for (let i = 0; i < n; i++) if (mix[i] !== 0) { any = true; break; }
        if (any || !meq.quiet()) meq.process(mix, n); else meq.settle();
      }

      // 5) Messsignal für die Latenz-Kalibrierung
      if (this.calib) this.runCalib(mix, f, n);

      // 6) Mithören (direkt, ohne Verzögerung)
      let mon = this.mon;
      const monT = this.monT;
      if (mon > 0 || monT > 0) {
        for (let i = 0; i < n; i++) { mon += (monT - mon) * sm; mix[i] += hist[(f + i) & HM] * mon; }
        this.mon = monT === 0 && mon < 1e-4 ? 0 : mon;
        this.monLast = fEnd;
      }

      // 7) Limiter → Ausgang: Der Mix kann nicht übersteuern.
      const lim = this.lim;
      let opk = this.opk;
      for (let i = 0; i < n; i++) {
        let y = lim.run(mix[i]);
        if (y > 1) y = 1; else if (y < -1) y = -1;
        outL[i] = y;
        this.ohist[(f + i) & HM] = y;
        if (outR) outR[i] = y;
        const a = y < 0 ? -y : y;
        if (a > opk) opk = a;
      }
      this.opk = opk;

      // 8) Klangerkennung: lernt nur, solange nichts aufgenommen wird und niemand mithört
      let rec = false;
      for (let k = 0; k < this.ops.length; k++) if (!this.ops[k].arm) { rec = true; break; }
      const learn = !rec && live > 0 && this.monT === 0 && this.mon === 0;      // ohne Mikrofon-Signal nichts lernen
      this.det.setLearn(learn); this.detR.setLearn(learn);
      this.pred.run(this.ohist, fEnd, 2 + Math.ceil(n / this.pred.PB)); // Nachholen: höchstens zwei Blöcke extra
      this.trackMix();
      this.feedDetect(fEnd);
      this.maybeSnap();

      // 9) Pegel und Wellenformen an die Oberfläche
      this.mCount += n;
      if (this.mCount >= this.mEvery) {
        this.mCount = 0;
        this.post({ type: 'm', i: this.ipk, r: this.rpk, c: this.clips, o: this.opk, g: lim.gmin });
        this.ipk = 0; this.rpk = 0; this.clips = 0; this.opk = 0; lim.gmin = 1;
      }
      this.pCount += n;
      if (this.pCount >= this.pEvery) {
        this.pCount = 0;
        for (const t of this.tracks) for (const ly of t.layers) if (ly.pdirty) this.sendPeaks(t, ly);
      }
      this.f = fEnd;
    }

    /**
     * Schicht mit eigenem EQ: erst mit ihrer Lautstärke in einen Zwischenpuffer, dort filtern, dann dazumischen.
     * Klingt die Schicht nicht (stumm, ausgeblendet) und der Filter nicht mehr nach, ruht er. Ohne wirksamen EQ wie bisher.
     */
    mixEq(ly, target, tmp, f, n, origin) {
      const eq = ly.eq;
      if (!eq || eq.idle) { this.mixLayer(ly, target, tmp, f, n, origin); return; }
      if (ly.g === 0 && target === 0 && eq.quiet()) { if (ly.next) this.swapNow(ly); eq.settle(); return; }
      const lt = this.ltmp;
      lt.fill(0, 0, n);
      this.mixLayer(ly, target, lt, f, n, origin);
      eq.process(lt, n);
      for (let i = 0; i < n; i++) tmp[i] += lt[i];
    }

    /** Eine Schicht in den Zwischenpuffer mischen, Verstärkung (Lautstärke) weich zum Ziel führen. */
    mixLayer(ly, target, tmp, f, n, origin) {
      let gl = ly.g;
      if (gl === 0 && target === 0) { if (ly.next) this.swapNow(ly); return; }
      const b = ly.buf, len = b.length;
      let p = mod(f - origin, len);
      if (ly.next) {
        const nb = ly.next, XN = 1024, sm = this.sm;
        let a = ly.xf;
        for (let i = 0; i < n; i++) {
          gl += (target - gl) * sm;
          const w = a < XN ? a / XN : 1;
          a++;
          tmp[i] += (b[p] + (nb[p] - b[p]) * w) * gl;
          if (++p === len) p = 0;
        }
        ly.g = Math.abs(gl - target) < 1e-5 ? target : gl;
        ly.xf = a;
        if (a >= XN) this.swapNow(ly);
        return;
      }
      if (gl === target) {
        if (gl === 1) for (let i = 0; i < n; i++) { tmp[i] += b[p]; if (++p === len) p = 0; }
        else for (let i = 0; i < n; i++) { tmp[i] += b[p] * gl; if (++p === len) p = 0; }
        return;
      }
      const sm = this.sm;
      for (let i = 0; i < n; i++) { gl += (target - gl) * sm; tmp[i] += b[p] * gl; if (++p === len) p = 0; }
      ly.g = Math.abs(gl - target) < 1e-5 ? target : gl;
    }

    // ───────────────────────── Latenz-Kalibrierung ─────────────────────────
    /**
     * Spielt fünf Gleittöne (120 ms, 200 Hz → 10 kHz) und zeichnet auf, was das Mikrofon hört –
     * dazu 0,2 s davor (Ruhepegel). Gleittöne sind lang genug, dass die Geräuschunterdrückung
     * mancher Handys sie nicht wie einen Klick entfernt, und ergeben trotzdem eine scharfe
     * Zeitmarke. Abstand 0,8 s: Auch Verzögerungen bis 0,6 s (Bluetooth) bleiben eindeutig.
     */
    calibStart(id) {
      const sr = this.sr, m = Math.round(0.12 * sr), f0 = 200, f1 = Math.min(10000, 0.45 * sr), T = m / sr;
      const chirp = new Float32Array(m), kl = Math.log(f1 / f0), fade = Math.round(0.005 * sr);
      for (let i = 0; i < m; i++) {
        const ph = ((2 * Math.PI * f0 * T) / kl) * (Math.exp((i / m) * kl) - 1);
        let w = 1;
        if (i < fade) w = 0.5 - 0.5 * Math.cos((Math.PI * i) / fade);
        else if (i >= m - fade) w = 0.5 - 0.5 * Math.cos((Math.PI * (m - 1 - i)) / fade);
        chirp[i] = Math.sin(ph) * w * 0.6;
      }
      const N = 5, gap = Math.round(0.8 * sr), pre = Math.round(0.2 * sr), start = this.f + Math.round(0.4 * sr);
      const emits = [];
      for (let k = 0; k < N; k++) emits.push(start + k * gap);
      // Eine neue Messung ersetzt eine ältere: Ergebnisse tragen die Kennung ihrer Anfrage.
      this.calib = { id: id == null ? 0 : id, chirp, emits, from: start - pre, end: emits[N - 1] + gap, stop: false };
    }

    /** Messung abbrechen: Ein gerade klingender Gleitton läuft aus (kein Knacken), die übrigen entfallen. */
    calibStop(id) {
      const c = this.calib;
      if (!c || (id != null && c.id !== id)) return;
      const m = c.chirp.length, f = this.f;
      c.emits = c.emits.filter((e) => e < f && e + m > f);
      c.end = c.emits.length ? c.emits[0] + m : f;
      c.stop = true;
    }

    runCalib(mix, f, n) {
      const c = this.calib, m = c.chirp.length, fe = f + n;
      for (let k = 0; k < c.emits.length; k++) {
        const e = c.emits[k];
        if (e >= fe || e + m <= f) continue;
        if (!c.stop && e >= f) this.post({ type: 'calibP', id: c.id, k: k + 1, n: c.emits.length }); // Fortschritt
        const a = Math.max(f, e), b = Math.min(fe, e + m);
        for (let x = a; x < b; x++) mix[x - f] += c.chirp[x - e];
      }
      if (fe >= c.end) {
        this.calib = null;
        if (c.stop) return;
        const s = c.from, len = c.end - s, data = new Float32Array(len), HM = this.HM;
        for (let i = 0; i < len; i++) data[i] = this.hist[(s + i) & HM];
        this.post({ type: 'calib', id: c.id, data, emits: c.emits.map((e) => e - s), chirp: c.chirp, sr: this.sr }, [data.buffer]);
      }
    }

    // ───────────────────────── Ausgaben an die Oberfläche ─────────────────────────
    sendPeaks(t, ly) {
      ly.pdirty = false;
      this.post({ type: 'peaks', t: t.i, id: ly.id, p: ly.peaks.slice() });
    }

    event(name, t) { this.post({ type: 'event', name, t }); }

    emitState() {
      const o = this.open;
      this.post({
        type: 'state',
        L: this.L, origin: this.origin, playing: this.playing,
        // Position im Stand, Loop, letzter bearbeiteter Sprung, Ende ohne Loop (Frame, 0 = keins), Sprung unterwegs (−1 = keiner)
        pos: this.pos, loop: this.loop, seek: this.seekId, endX: this.endX === null ? 0 : this.endX, jump: this.seekTo === null ? -1 : this.seekTo, segX: this.segX,
        open: o ? { t: o.t.i, k: o.k, x0: o.x0, first: !!o.first, id: o.layer ? o.layer.id : 0, arm: !!o.arm, mode: o.mode, end: o.end < Infinity ? o.end : 0, lin: !!o.lin } : null,
        tracks: this.tracks.map((t) => ({
          s: t.state, len: t.len,
          layers: t.layers.map((l) => ({ id: l.id, muted: l.muted, vol: l.vol, eq: l.eqp, name: l.name || '', full: !!l.full })),
          undo: Math.max(0, t.layers.length - 1), redo: t.redo.length,
        })),
      });
    }
  }

  // ───────────────────────── Hilfsfunktionen (Hauptthread) ─────────────────────────

  /**
   * Wertet die Latenz-Messung aus. Je Testton: verallgemeinerte Kreuzkorrelation (GCC, spektral
   * weitgehend geglättet) zwischen gesendetem Gleitton und Aufnahme – unempfindlich gegen
   * Klangfärbung von Lautsprecher und Mikrofon und gegen Hall. Zeitmarke ist der früheste starke
   * Gipfel (Direktschall). Gültig, wenn mindestens drei Töne auf ±4 ms übereinstimmen.
   * Ergebnis: { lag (Frames) | null, why: 'ok' | 'silent' | 'unclear' | 'unstable', level, noise }.
   */
  function calibAnalyze(data, emits, chirp, sr) {
    const m = chirp.length, maxLag = Math.round(0.6 * sr), W = maxLag + m;
    const NF = pow2(W + m), H = NF >> 1, p = fftPlan(NF);
    const cr = new Float64Array(NF), ci = new Float64Array(NF);
    for (let i = 0; i < m; i++) cr[i] = chirp[i];
    fft(cr, ci, p, false);
    const k1 = Math.max(1, Math.ceil((250 * NF) / sr)), k2 = Math.min(H - 1, Math.floor((Math.min(9000, 0.45 * sr) * NF) / sr));
    // Ruhepegel vor dem ersten Ton, Spitzenpegel in den Messfenstern
    let nE = 0;
    const e0 = Math.min(emits[0], data.length);
    for (let i = 0; i < e0; i++) nE += data[i] * data[i];
    const noise = e0 ? Math.sqrt(nE / e0) : 0;
    let level = 0;
    const lags = [], re = new Float64Array(NF), im = new Float64Array(NF);
    for (const e of emits) {
      re.fill(0); im.fill(0);
      for (let i = 0; i < W && e + i < data.length; i++) {
        const v = data[e + i];
        re[i] = v;
        if (v > level) level = v; else if (-v > level) level = -v;
      }
      fft(re, im, p, false);
      for (let k = 0; k <= H; k++) {
        let yr = 0, yi = 0;
        if (k >= k1 && k <= k2) {
          const xr = re[k], xi = im[k], sR = cr[k], sI = -ci[k];
          yr = xr * sR - xi * sI; yi = xr * sI + xi * sR;
          const a = Math.pow(yr * yr + yi * yi, 0.4);            // Betrag^0,8: fast vollständig geglättet
          if (a > 0) { yr /= a; yi /= a; }
        }
        re[k] = yr; im[k] = yi;
        if (k > 0 && k < H) { re[NF - k] = yr; im[NF - k] = -yi; }
      }
      fft(re, im, p, true);
      let best = 0, e2 = 0;
      for (let l = 0; l <= maxLag; l++) { const v = re[l] < 0 ? -re[l] : re[l]; e2 += v * v; if (v > best) best = v; }
      if (!(best > 0) || !(best >= 8 * Math.sqrt(e2 / (maxLag + 1)))) continue;  // kein klarer Gipfel
      // frühester starker Gipfel (Direktschall), dort das lokale Maximum innerhalb 1 ms
      let l0 = 0;
      while (l0 < maxLag && (re[l0] < 0 ? -re[l0] : re[l0]) < 0.5 * best) l0++;
      let lb = l0, vb = 0;
      for (let l = l0, le = Math.min(maxLag, l0 + Math.round(0.001 * sr)); l <= le; l++) {
        const v = re[l] < 0 ? -re[l] : re[l];
        if (v > vb) { vb = v; lb = l; }
      }
      lags.push(lb);
    }
    const heard = level > 0.004 && level > 6 * noise;
    const found = lags.length;
    if (!heard) return { lag: null, why: 'silent', level, noise, found };
    if (found < 3) return { lag: null, why: 'unclear', level, noise, found };
    const sorted = lags.slice().sort((a, b) => a - b), med = sorted[sorted.length >> 1];
    const near = lags.filter((l) => Math.abs(l - med) <= 0.004 * sr);
    if (near.length < 3) return { lag: null, why: 'unstable', level, noise, found };
    return { lag: near.reduce((a, b) => a + b, 0) / near.length, why: 'ok', level, noise, found };
  }

  /** Findet die Roundtrip-Latenz (in Frames) oder null. */
  function analyzeCalib(data, emits, chirp, sr) { return calibAnalyze(data, emits, chirp, sr).lag; }

  /**
   * Abklingzeit eines EQ in Samples (auf −140 dB): je wirkendem Band aus dem Polradius ρ seiner Zustandsmatrix
   * [[2a1−1, −2a2], [2a2, 1−2a3]], über die Bänder in Reihe aufsummiert (vorsichtig).
   */
  function eqRingN(p, sr) {
    const c = new Float64Array(8);
    let n = 0;
    for (let i = 0; i < EQ_N; i++) {
      const b = p.b[i];
      if (!p.on || (!eqCut(b[0]) && b[2] === 0)) continue;
      svfCoefs(b[0], b[1], b[2], b[3], sr, c);
      const m11 = 2 * c[0] - 1, m12 = -2 * c[1], m21 = 2 * c[1], m22 = 1 - 2 * c[2];
      const T = m11 + m22, Dt = m11 * m22 - m12 * m21, disc = (T * T) / 4 - Dt;
      const rho = disc < 0 ? Math.sqrt(Dt) : Math.max(Math.abs(T / 2 + Math.sqrt(disc)), Math.abs(T / 2 - Math.sqrt(disc)));
      if (rho > 0 && rho < 1) n += Math.ceil(Math.log(1e-7) / Math.log(rho));
    }
    return n;
  }

  /**
   * EQ über eine Loop-Runde x (Länge L, in place), eingeschwungen wie in der Wiedergabe: Der Filter verarbeitet zuerst
   * die Zeit vor dem Anfang, bis er ausgeklungen wäre (mindestens 0,5 s; der Loop wiederholt sich), dann die Runde.
   * So gleicht der Anfang der Datei dem Klang nach jedem Rundensprung, und die Naht bleibt unhörbar.
   */
  function* eqCycle(x, L, p, sr) {
    const eq = new EqProc(sr), CK = 16384, buf = new Float32Array(Math.min(CK, L));
    eq.set(p, true);
    const W = Math.min(Math.round(60 * sr), Math.max(Math.round(0.5 * sr), eqRingN(p, sr)));
    let pos = mod(-W, L), left = W;
    while (left > 0) {
      const m = Math.min(buf.length, left, L - pos);
      buf.set(x.subarray(pos, pos + m));
      eq.process(buf, m);
      pos += m; if (pos === L) pos = 0; left -= m;
      yield;
    }
    for (let o = 0; o < L; o += CK) { const e = Math.min(L, o + CK); eq.process(x.subarray(o, e), e - o); yield; }
  }

  /** EQ von Anfang bis Ende (in place), wie beim Abspielen ohne Loop: Der Filter beginnt in Ruhe. */
  function* eqLine(x, L, p, sr) {
    const eq = new EqProc(sr), CK = 16384;
    eq.set(p, true);
    for (let o = 0; o < L; o += CK) { const e = Math.min(L, o + CK); eq.process(x.subarray(o, e), e - o); yield; }
  }

  /**
   * Der Mix, wie er klingt: Schichten mit Lautstärke und EQ, dann der Master-EQ, dann der Limiter gegen Übersteuern.
   * Mit Loop (lin = false) eine nahtlose Runde; ohne Loop einmal von Anfang bis Ende (Filter und Limiter beginnen in
   * Ruhe, kurze Ein- und Ausblende wie beim Abspielen). Generator: gibt die Oberfläche zwischendurch frei (yield).
   * Ergebnis: Float32Array oder null.
   */
  function* mixSteps(layers, L, sr, meq, lin) {
    const act = (layers || []).filter((l) => l && l.buf && l.buf.length && l.vol > 0);
    if (!act.length || !(L > 0)) return null;
    const mix = new Float32Array(L);
    let one = null;
    for (const l of act) {
      const b = l.buf, len = b.length, v = l.vol, p = eqSanitize(l.eq);
      const dst = l.eq && !eqFlat(p) ? (one = one || new Float32Array(L)) : null;
      let q = 0;
      if (!dst) {
        for (let i = 0; i < L; i++) { mix[i] += b[q] * v; if (++q === len) q = 0; if ((i & 65535) === 65535) yield; }
        yield;
        continue;
      }
      for (let i = 0; i < L; i++) { dst[i] = b[q] * v; if (++q === len) q = 0; if ((i & 65535) === 65535) yield; }
      yield* (lin ? eqLine(dst, L, p, sr) : eqCycle(dst, L, p, sr));
      for (let i = 0; i < L; i++) { mix[i] += dst[i]; if ((i & 65535) === 65535) yield; }
      yield;
    }
    const mp = eqSanitize(meq);
    if (meq && !eqFlat(mp)) yield* (lin ? eqLine(mix, L, mp, sr) : eqCycle(mix, L, mp, sr));
    const lim = new Limiter(sr), D = lim.D, out = new Float32Array(L);
    if (lin) {
      // Limiter frisch; seine Vorausschau (D) wird ausgeglichen, am Ende schieben D Nullen den Rest heraus
      for (let i = 0; i < L + D; i++) {
        let y = lim.run(i < L ? mix[i] : 0);
        if (i >= D) { if (y > 1) y = 1; else if (y < -1) y = -1; out[i - D] = y; }
        if ((i & 65535) === 65535) yield;
      }
      const fi = Math.min(L, Math.max(1, Math.round(0.002 * sr))), fo = Math.min(L, Math.max(1, Math.round(0.008 * sr)));
      for (let i = 0; i < fi; i++) out[i] *= i / fi;                 // Anfang: 2 ms
      for (let r = 1; r <= fo; r++) out[L - r] *= r / fo;            // Ende: wie beim Abspielen ohne Loop
      return out;
    }
    for (let pass = 0; pass < 2; pass++) {
      for (let i = 0; i < L; i++) {
        let y = lim.run(mix[i]);
        if (pass) { if (y > 1) y = 1; else if (y < -1) y = -1; out[mod(i - D, L)] = y; }
        if ((i & 65535) === 65535) yield;
      }
    }
    return out;
  }

  /** Wie mixSteps, in einem Zug. */
  function renderMix(layers, L, sr, meq, lin) {
    const it = mixSteps(layers, L, sr, meq, lin);
    for (;;) { const r = it.next(); if (r.done) return r.value; }
  }

  /** 16-Bit-PCM-WAV (mono) mit TPDF-Dither. */
  function encodeWav(x, sr) {
    const n = x.length, buf = new ArrayBuffer(44 + n * 2), v = new DataView(buf);
    const w = (o, s) => { for (let i = 0; i < s.length; i++) v.setUint8(o + i, s.charCodeAt(i)); };
    w(0, 'RIFF'); v.setUint32(4, 36 + n * 2, true); w(8, 'WAVE');
    w(12, 'fmt '); v.setUint32(16, 16, true); v.setUint16(20, 1, true); v.setUint16(22, 1, true);
    v.setUint32(24, sr, true); v.setUint32(28, sr * 2, true); v.setUint16(32, 2, true); v.setUint16(34, 16, true);
    w(36, 'data'); v.setUint32(40, n * 2, true);
    const pcm = new Int16Array(buf, 44, n);
    for (let i = 0; i < n; i++) {
      let s = Math.round(x[i] * 32766 + (Math.random() - Math.random()));
      if (s > 32767) s = 32767; else if (s < -32768) s = -32768;
      pcm[i] = s;
    }
    return buf;
  }

  // ───────────────────────── Echo herausrechnen (Hauptthread, portionsweise) ─────────────────────────

  const pow2 = (v) => { let n = 1; while (n < v) n <<= 1; return n; };
  const PLANS = new Map(), HANNS = new Map();

  /** Tabellen einer FFT der Länge n (Zweierpotenz). */
  function fftPlan(n) {
    let p = PLANS.get(n);
    if (p) return p;
    const rev = new Uint32Array(n), cs = new Float64Array(n >> 1), sn = new Float64Array(n >> 1);
    let bits = 0;
    while ((1 << bits) < n) bits++;
    for (let i = 0; i < n; i++) {
      let r = 0;
      for (let b = 0, v = i; b < bits; b++, v >>= 1) r = (r << 1) | (v & 1);
      rev[i] = r;
    }
    for (let i = 0; i < n >> 1; i++) { cs[i] = Math.cos((2 * Math.PI * i) / n); sn[i] = Math.sin((2 * Math.PI * i) / n); }
    p = { n, rev, cs, sn };
    PLANS.set(n, p);
    return p;
  }

  /** Komplexe FFT in place; inv = Rücktransformation (ohne 1/n). */
  function fft(re, im, p, inv) {
    const n = p.n, rev = p.rev, cs = p.cs, sn = p.sn, sg = inv ? 1 : -1;
    for (let i = 0; i < n; i++) {
      const j = rev[i];
      if (j > i) { let t = re[i]; re[i] = re[j]; re[j] = t; t = im[i]; im[i] = im[j]; im[j] = t; }
    }
    for (let size = 2; size <= n; size <<= 1) {
      const half = size >> 1, step = n / size;
      for (let i = 0; i < n; i += size) {
        for (let j = 0, k = 0; j < half; j++, k += step) {
          const wr = cs[k], wi = sg * sn[k], a = i + j, b = a + half;
          const xr = re[b] * wr - im[b] * wi, xi = re[b] * wi + im[b] * wr;
          re[b] = re[a] - xr; im[b] = im[a] - xi;
          re[a] += xr; im[a] += xi;
        }
      }
    }
  }

  function hann(n) {
    let w = HANNS.get(n);
    if (!w) {
      w = new Float64Array(n);
      for (let i = 0; i < n; i++) w[i] = 0.5 - 0.5 * Math.cos((2 * Math.PI * i) / n);
      HANNS.set(n, w);
    }
    return w;
  }

  /** Startpositionen von Analysefenstern; bei langen Aufnahmen gleichmäßig ausgedünnt. */
  function frameStarts(N, size, hop, full, max) {
    const span = full ? N : N - size;
    if (span < 0) return [];
    const n = Math.min(max, Math.floor(span / hop) + (full ? 0 : 1)) || 1;
    const step = full ? N / n : n > 1 ? span / (n - 1) : 0, out = [];
    for (let i = 0; i < n; i++) out.push(Math.round(i * step));
    return out;
  }

  /** Kopiert k Werte aus dem Ringpuffer src ab Index s (zyklisch) nach dst[o …]. */
  function cpy(dst, o, src, s, k) {
    const L = src.length;
    s = mod(s, L);
    while (k > 0) {
      const c = Math.min(k, L - s);
      dst.set(src.subarray(s, s + c), o);
      o += c; k -= c; s = 0;
    }
  }

  /**
   * Analyseabschnitt (Vorlauf, Aufnahme) aus Teilen { s, n, src, off }: Wert(t) = src[off + t − s] für
   * t ∈ [s, s + n), sonst 0. Ein zyklischer Abschnitt (circ) ist eine ganze Loop-Runde aus einem Teil;
   * seine Werte wiederholen sich mit der Periode n.
   *   sg.cx(dst, o, t0, k): Mikrofon x(t0 … t0+k) → dst[o …];  sg.cr(…): Wiedergabe r(u) ebenso
   */
  function segment(n, circ, xp, rp) {
    const fill = (parts) => (dst, o, t0, k) => {
      if (circ) { const q = parts[0]; cpy(dst, o, q.src, q.off + t0 - q.s, k); return; }
      dst.fill(0, o, o + k);
      for (const q of parts) {
        const s = Math.max(t0, q.s), e = Math.min(t0 + k, q.s + q.n);
        if (e > s) cpy(dst, o + s - t0, q.src, q.off + s - q.s, e - s);
      }
    };
    return { n, circ, cx: fill(xp), cr: fill(rp) };
  }

  /** Gewicht bei t: je Block von W Samples, linear interpoliert (zyklische Abschnitte: periodisch). */
  function wAt(sg, t) {
    const w = sg.w, nb = w.length;
    if (sg.circ) t = mod(t, sg.n);
    const u = t / sg.W - 0.5, b = Math.floor(u), f = u - b;
    let i0 = b, i1 = b + 1;
    if (sg.circ) { i0 = mod(i0, nb); i1 = mod(i1, nb); } else { i0 = i0 < 0 ? 0 : i0 >= nb ? nb - 1 : i0; i1 = i1 < 0 ? 0 : i1 >= nb ? nb - 1 : i1; }
    return w[i0] + (w[i1] - w[i0]) * f;
  }

  /** √Gewicht je Sample im Trainingsfenster: out[i] = √wAt(sg, a + i), i < b − a (stückweise linear, ohne Modulo je Sample). */
  function* sqrtWSteps(sg, out) {
    const a = sg.a, b = sg.b, W = sg.W, w = sg.w, nb = w.length, circ = sg.circ;
    const at = (k) => (circ ? w[mod(k, nb)] : w[k < 0 ? 0 : k >= nb ? nb - 1 : k]);
    let work = 0;
    for (let k = Math.floor(a / W - 0.5); ; k++) {
      const c = (k + 0.5) * W, t0 = Math.max(a, Math.ceil(c)), t1 = Math.min(b, Math.ceil(c + W));
      if (t0 >= b) break;
      if (t0 >= t1) continue;
      const w0 = at(k), dw = (at(k + 1) - w0) / W;
      if (dw === 0) out.fill(w0 > 0 ? Math.sqrt(w0) : 0, t0 - a, t1 - a);
      else for (let t = t0; t < t1; t++) { const v = w0 + dw * (t - c); out[t - a] = v > 0 ? Math.sqrt(v) : 0; }
      work += t1 - t0;
      if (work >= 65536) { work = 0; yield; }
    }
  }

  /**
   * Gewichtete Korrelationen nach der Autokorrelationsmethode (die Toeplitz-Matrix bleibt so
   * positiv semidefinit): q(t) = √w(t)·r(t−d), y(t) = √w(t)·x(t) im Trainingsfenster [a, b), sonst 0
   * (ganze Runde: periodisch).  C[k] = Σ y(t)·q(t−k),  R[k] = Σ q(t)·q(t−k),  k < Lh.
   * Blockweise per FFT; je zwei Blöcke teilen sich drei FFTs. Daten: sg.xw = x(a …), sg.rw = r(a − M − d …).
   */
  function* corrSteps(segs, Lh) {
    const NF = Lh << 2, Bk = NF - Lh, HN = NF >> 1, p = fftPlan(NF);
    const ar = new Float64Array(NF), ai = new Float64Array(NF), br = new Float64Array(NF), bi = new Float64Array(NF);
    const sr = new Float64Array(NF), si = new Float64Array(NF);
    const CAr = new Float64Array(HN + 1), CAi = new Float64Array(HN + 1), CQr = new Float64Array(HN + 1), CQi = new Float64Array(HN + 1);
    for (const sg of segs) {
      const a = sg.a, b = sg.b, n = sg.n, per = sg.per, xw = sg.xw, rw = sg.rw, M = sg.M, sw = new Float32Array(b - a);
      yield* sqrtWSteps(sg, sw);
      // Blöcke ohne Gewicht (q-Verlauf eingeschlossen) tragen nichts bei
      const used = (tb) => {
        const i0 = tb - Lh - a, i1 = Math.min(b, tb + Bk) - a;
        if (i0 < 0 && per) return true;
        for (let i = Math.max(0, i0); i < i1; i++) if (sw[i] > 0) return true;
        return false;
      };
      // Block ab tb: y und q (Position Lh …) sowie der q-Verlauf ab t = tb − Lh (Position 0 …)
      const fill = (tb, yr, qb, sq) => {
        const nb = Math.min(Bk, b - tb), o = tb - a;
        yr.fill(0); qb.fill(0);
        for (let i = 0; i < nb; i++) {
          const s = sw[o + i], q = s * rw[o + i + M];
          yr[Lh + i] = s * xw[o + i]; qb[Lh + i] = q; sq[Lh + i] = q;
        }
        for (let j = 0; j < Lh; j++) {
          const t = tb - Lh + j;
          sq[j] = t >= a ? sw[t - a] * rw[t - a + M] : per ? sw[t + n] * rw[t - a + M] : 0;
        }
        sq.fill(0, Lh + nb);
      };
      const starts = [];
      for (let tb = a; tb < b; tb += Bk) if (used(tb)) starts.push(tb);
      for (let s = 0; s < starts.length; s += 2) {
        const tb = starts[s], two = s + 1 < starts.length;
        fill(tb, ar, ai, sr);
        fft(ar, ai, p, false);
        yield;
        if (two) { fill(starts[s + 1], br, bi, si); fft(br, bi, p, false); yield; } else si.fill(0);
        fft(sr, si, p, false);
        for (let k = 0; k <= HN; k++) {
          const nk = (NF - k) & (NF - 1);
          const s1r = 0.5 * (sr[k] + sr[nk]), s1i = 0.5 * (si[k] - si[nk]);
          let yr = 0.5 * (ar[k] + ar[nk]), yi = 0.5 * (ai[k] - ai[nk]);
          let qr = 0.5 * (ai[k] + ai[nk]), qi = 0.5 * (ar[nk] - ar[k]);
          CAr[k] += yr * s1r + yi * s1i; CAi[k] += yi * s1r - yr * s1i;
          CQr[k] += qr * s1r + qi * s1i; CQi[k] += qi * s1r - qr * s1i;
          if (two) {
            const s2r = 0.5 * (si[k] + si[nk]), s2i = 0.5 * (sr[nk] - sr[k]);
            yr = 0.5 * (br[k] + br[nk]); yi = 0.5 * (bi[k] - bi[nk]);
            qr = 0.5 * (bi[k] + bi[nk]); qi = 0.5 * (br[nk] - br[k]);
            CAr[k] += yr * s2r + yi * s2i; CAi[k] += yi * s2r - yr * s2i;
            CQr[k] += qr * s2r + qi * s2i; CQi[k] += qi * s2r - qr * s2i;
          }
        }
        yield;
      }
    }
    // C und R (beide reell) aus einer inversen FFT von CA + j·CQ
    for (let k = 0; k <= HN; k++) { ar[k] = CAr[k] - CQi[k]; ai[k] = CAi[k] + CQr[k]; }
    for (let k = HN + 1; k < NF; k++) { const kk = NF - k; ar[k] = CAr[kk] + CQi[kk]; ai[k] = CQr[kk] - CAi[kk]; }
    fft(ar, ai, p, true);
    const C = new Float64Array(Lh), R = new Float64Array(Lh);
    for (let k = 0; k < Lh; k++) { C[k] = ar[k] / NF; R[k] = ai[k] / NF; }
    return { C, R };
  }

  /** Löst R·h = C für symmetrisches Toeplitz-R (Levinson), mit leichter Regularisierung. null = instabil. */
  function* levinsonSteps(r, b, lam) {
    const n = r.length, x = new Float64Array(n), a = new Float64Array(n);
    const r0 = r[0] * (1 + lam);
    if (!(r0 > 0)) return null;
    let e = r0, work = 0;
    a[0] = 1; x[0] = b[0] / r0;
    for (let i = 1; i < n; i++) {
      let acc = 0, acc2 = 0;
      for (let j = 0; j < i; j++) { const rv = r[i - j]; acc += a[j] * rv; acc2 += x[j] * rv; }
      const k = -acc / e;
      for (let j = 1, l = i - 1; j <= l; j++, l--) {            // a ← a + k·(a rückwärts), in place
        const aj = a[j], al = a[l];
        a[j] = aj + k * al;
        if (j !== l) a[l] = al + k * aj;
      }
      a[i] = k;
      e *= 1 - k * k;
      if (!(e > 1e-12 * r0)) return null;
      const mu = (b[i] - acc2) / e;
      for (let j = 0; j <= i; j++) x[j] += mu * a[i - j];
      work += i;
      if (work > 100000) { work = 0; yield; }
    }
    return x;
  }

  /** Faltung e(t) = Σ h[k]·v(t−k) für t ∈ [t0, t1) → out[t − t0]; get(dst, o, u, k) liefert v(u … u+k). Zwei Blöcke je FFT. */
  function* convSteps(get, h, t0, t1, out) {
    const Lh = h.length, NF = pow2(Lh) << 2, Bc = NF - Lh, p = fftPlan(NF);
    const Hr = new Float64Array(NF), Hi = new Float64Array(NF);
    for (let i = 0; i < Lh; i++) Hr[i] = h[i];
    fft(Hr, Hi, p, false);
    const re = new Float64Array(NF), im = new Float64Array(NF);
    for (let tb = t0; tb < t1; tb += 2 * Bc) {
      const tc = tb + Bc, n1 = Math.min(Bc, t1 - tb), n2 = tc < t1 ? Math.min(Bc, t1 - tc) : 0;
      get(re, 0, tb - Lh, n1 + Lh); re.fill(0, n1 + Lh);
      if (n2) { get(im, 0, tc - Lh, n2 + Lh); im.fill(0, n2 + Lh); } else im.fill(0);
      fft(re, im, p, false);
      if (NF > 8192) yield;
      for (let k = 0; k < NF; k++) {
        const u = re[k], v = im[k], hr = Hr[k], hi = Hi[k];
        re[k] = u * hr - v * hi; im[k] = u * hi + v * hr;
      }
      fft(re, im, p, true);
      for (let i = 0; i < n1; i++) out[tb - t0 + i] = re[Lh + i] / NF;
      for (let i = 0; i < n2; i++) out[tc - t0 + i] = im[Lh + i] / NF;
      yield;
    }
  }

  /** Verzögerung Wiedergabe → Mikrofon per GCC-PHAT über alle Abschnitte. Ergebnis: { lag, sig } oder null. */
  function* gccSteps(segs, sr) {
    const NG = pow2(0.34 * sr), HG = NG >> 1, pg = fftPlan(NG), wg = hann(NG);
    const re = new Float64Array(NG), im = new Float64Array(NG);
    const cr = new Float64Array(HG + 1), ci = new Float64Array(HG + 1), cq = new Float64Array(HG + 1);
    let tot = 0;
    for (const sg of segs) tot += sg.n;
    for (const sg of segs) {
      const max = Math.max(4, Math.round((120 * sg.n) / tot));
      for (const s0 of frameStarts(sg.n, NG, HG, sg.circ, max)) {
        sg.cx(re, 0, s0, NG); sg.cr(im, 0, s0, NG);
        for (let i = 0; i < NG; i++) { const w = wg[i]; re[i] *= w; im[i] *= w; }
        fft(re, im, pg, false);
        for (let k = 0; k <= HG; k++) {
          const nk = (NG - k) & (NG - 1);
          const xr = 0.5 * (re[k] + re[nk]), xi = 0.5 * (im[k] - im[nk]);
          const rr = 0.5 * (im[k] + im[nk]), ri = 0.5 * (re[nk] - re[k]);
          cr[k] += xr * rr + xi * ri; ci[k] += xi * rr - xr * ri; cq[k] += rr * rr + ri * ri;
        }
        yield;
      }
    }
    let mq = 0;
    for (let k = 0; k <= HG; k++) if (cq[k] > mq) mq = cq[k];
    if (!(mq > 0)) return null;
    re.fill(0); im.fill(0);
    const k1 = Math.max(1, Math.ceil((150 * NG) / sr)), k2 = Math.min(HG - 1, Math.floor((Math.min(8000, 0.45 * sr) * NG) / sr));
    for (let k = k1; k <= k2; k++) {
      if (cq[k] < 1e-6 * mq) continue;
      const a = Math.hypot(cr[k], ci[k]);
      if (!(a > 0)) continue;
      re[k] = cr[k] / a; im[k] = ci[k] / a;
      re[NG - k] = re[k]; im[NG - k] = -im[k];
    }
    fft(re, im, pg, true);
    const lo = -Math.round(0.06 * sr), hi = Math.min(HG - 1, Math.round(0.12 * sr));
    let best = 0, lag = 0, e2 = 0, cnt = 0;
    for (let l = lo; l <= hi; l++) {
      const v = re[l & (NG - 1)], a = v < 0 ? -v : v;
      e2 += v * v; cnt++;
      if (a > best) { best = a; lag = l; }
    }
    return { lag, sig: best / Math.sqrt(e2 / cnt) };
  }

  /**
   * Echo abziehen – je Frequenzband (Oktaven) und Abschnitt (0,25 s) geprüft. Abgelehnt wird nur, wo das
   * geschätzte Echo dominiert (|E|² ≥ |X−E|²) und der Abzug trotzdem Energie hinzufügt (|X−E|² > |X|²):
   * Dort ist die Schätzung nachweislich falsch (z. B. Handy bewegt). Ein Energietest in Bereichen mit
   * eigenem Spiel wäre dagegen unzuverlässig: Spiel und Echo sind musikalisch verwandt und laufen oft
   * phasengleich oder gegenphasig – dann sinkt die Energie beim Abzug nicht, obwohl er stimmt.
   * Ergebnis: null (nichts Nennenswertes entfernt oder die Schätzung taugt nicht) oder { erle }.
   */
  function* subtractSteps(X, pos0, N, ech, sr, full) {
    const len = X.length, F = pow2(0.02 * sr), Hs = F >> 1, p = fftPlan(F);
    const win = new Float64Array(F);
    for (let i = 0; i < F; i++) win[i] = Math.sqrt(0.5 - 0.5 * Math.cos((2 * Math.PI * i) / F));
    const EDGES = [300, 600, 1200, 2400, 4800, 9600], NB = EDGES.length + 1, band = new Uint8Array(Hs + 1);
    for (let k = 0; k <= Hs; k++) { const fq = (k * sr) / F; let b = 0; while (b < EDGES.length && fq >= EDGES[b]) b++; band[k] = b; }
    const nf = Math.ceil(N / Hs) + 1, BF = Math.max(1, Math.round((0.25 * sr) / Hs)), NC = Math.ceil(nf / BF) * NB;
    const A = new Float64Array(NC), B = new Float64Array(NC), C = new Float64Array(NC);
    const re = new Float64Array(F), im = new Float64Array(F);
    // Fenster f umfasst t = (f−1)·Hs … +F (außerhalb der Aufnahme 0)
    const frame = (f, xr, er) => {
      const s = (f - 1) * Hs;
      for (let i = 0; i < F; i++) {
        const t = s + i;
        if (t >= 0 && t < N) {
          const w = win[i];
          if (xr) { let q = pos0 + t; if (q >= len) q -= len; xr[i] = X[q] * w; }
          er[i] = ech[t] * w;
        } else { if (xr) xr[i] = 0; er[i] = 0; }
      }
    };
    for (let f = 0; f < nf; f++) {
      frame(f, re, im);
      fft(re, im, p, false);
      const o = ((f / BF) | 0) * NB;
      for (let k = 1; k < Hs; k++) {
        const nk = F - k;
        const xr = 0.5 * (re[k] + re[nk]), xi = 0.5 * (im[k] - im[nk]);
        const er = 0.5 * (im[k] + im[nk]), ei = 0.5 * (re[nk] - re[k]);
        const yr = xr - er, yi = xi - ei, ay = yr * yr + yi * yi, ae = er * er + ei * ei, j = o + band[k];
        A[j] += xr * xr + xi * xi; B[j] += ay; C[j] += ae;
      }
      if ((f & 31) === 31) yield;
    }
    const g = new Uint8Array(NC);
    let ex = 0, ey = 0, dA = 0, dB = 0, all = 1;
    for (let j = 0; j < NC; j++) {
      g[j] = B[j] > A[j] && C[j] >= B[j] ? 0 : 1;
      all &= g[j];
      ex += A[j]; ey += g[j] ? B[j] : A[j];
      if (C[j] >= 0.25 * A[j]) { dA += A[j]; dB += B[j]; }      // hier dominiert das (geschätzte) Echo
    }
    const erle = ey > 0 ? 10 * Math.log10(ex / ey) : 60;
    if (!(erle >= 0.05)) return null;                              // nichts Nennenswertes zu entfernen
    if (dA > 0 && !(dB < 0.8 * dA)) return null;                   // wo das Echo dominiert, hilft die Schätzung nicht
    yield;
    if (!all) {
      // Nur die angenommenen Bänder abziehen: E' = ISTFT(g·STFT(E)); je FFT zwei Fenster
      const out = new Float32Array(N);
      for (let f = 0; f < nf; f += 2) {
        const f2 = f + 1 < nf;
        frame(f, null, re);
        if (f2) frame(f + 1, null, im); else im.fill(0);
        fft(re, im, p, false);
        const o1 = ((f / BF) | 0) * NB, o2 = (((f + 1) / BF) | 0) * NB;
        for (let k = 0; k <= Hs; k++) {
          const b = band[k], g1 = g[o1 + b], g2 = f2 ? g[o2 + b] : 0;
          if (g1 === 1 && g2 === 1) continue;
          const nk = (F - k) & (F - 1), zr = re[k], zi = im[k], wr = re[nk], wi = im[nk];
          const e1r = 0.5 * (zr + wr), e1i = 0.5 * (zi - wi), e2r = 0.5 * (zi + wi), e2i = 0.5 * (wr - zr);
          re[k] = g1 * e1r - g2 * e2i; im[k] = g1 * e1i + g2 * e2r;
          if (nk !== k) { re[nk] = g1 * e1r + g2 * e2i; im[nk] = g2 * e2r - g1 * e1i; }
        }
        fft(re, im, p, true);
        const s1 = (f - 1) * Hs, s2 = f * Hs;
        for (let i = 0; i < F; i++) {
          const w = win[i] / F, t1 = s1 + i, t2 = s2 + i;
          if (t1 >= 0 && t1 < N) out[t1] += re[i] * w;
          if (f2 && t2 >= 0 && t2 < N) out[t2] += im[i] * w;
        }
        if ((f & 31) === 30) yield;
      }
      if (full) {
        // Ganze Runde: Ende und Anfang liegen im Loop nebeneinander. Die Abschnitte dort sind getrennt geprüft
        // worden – damit der Abzug an der Naht nicht springt (Knacks in jeder Runde), läuft er auf beiden Seiten
        // über 10 ms in das volle (stetige) Echo über.
        const R = Math.min(N >> 1, Math.round(0.01 * sr));
        for (let t = 0; t < R; t++) {
          const w = t / R, u = N - 1 - t;
          out[t] = ech[t] + (out[t] - ech[t]) * w;
          out[u] = ech[u] + (out[u] - ech[u]) * w;
        }
      }
      ech = out;
    }
    for (let t = 0; t < N; t++) {
      let q = pos0 + t; if (q >= len) q -= len;
      X[q] -= ech[t];
      if ((t & 65535) === 65535) yield;
    }
    return { erle };
  }

  /** Je Block von W Samples: Rest² und Echo² summieren (Samples i0 … i1 des Fensters ab a). */
  function blockSums(xw, e, a, W, i0, i1, s2, e2, cnt) {
    for (let i = i0; i < i1; i++) {
      const ev = e[i], v = xw[i] - ev, k = ((a + i) / W) | 0;
      s2[k] += v * v; e2[k] += ev * ev; cnt[k]++;
    }
  }

  /** Energie von Mikrofon und Wiedergabe je Block (Samples i0 … i1 des Fensters ab a; rw ab Versatz M). */
  function blockEnergy(xw, rw, M, a, W, i0, i1, ex, er) {
    for (let i = i0; i < i1; i++) {
      const k = ((a + i) / W) | 0, x = xw[i], r = rw[i + M];
      ex[k] += x * x; er[k] += r * r;
    }
  }

  /** Summen x² und (x − e)² über Samples mit Blockgewicht ≥ 0,5 → out[0], out[1]. */
  function scoreSums(xw, e, w, a, W, i0, i1, out) {
    let ex = 0, ey = 0;
    for (let i = i0; i < i1; i++) {
      if (!(w[((a + i) / W) | 0] >= 0.5)) continue;
      const v = xw[i], r = v - e[i];
      ex += v * v; ey += r * r;
    }
    out[0] += ex; out[1] += ey;
  }

  /**
   * Verzögerung (GCC-PHAT) und Weg Lautsprecher → Mikrofon (FIR, kleinste Quadrate, iterativ neu gewichtet)
   * aus den Abschnitten segs schätzen. hasPre: Der erste Durchgang nutzt nur den Vorlauf (Abschnitte außer rec
   * und rec vor rt0). score: zusätzlich die Unterdrückung in Blöcken ohne eigenes Spiel messen (erle, dB).
   * Ergebnis: null oder { h, d, lag, sig, erle }; h beginnt bei Verzögerung d (Samples der Zeitachse).
   */
  function* fitSteps(segs, rec, rt0, hasPre, sr, score) {
    // 1) Verzögerung
    const g = yield* gccSteps(segs, sr);
    if (!g || !(g.sig >= 7)) return null;                          // kein klares Echo (z. B. Kopfhörer)
    const lag = g.lag, sig = g.sig;

    // 2) Weg schätzen. Das Filter beginnt 1,5 ms vor dem Direktschall.
    const Lh = Math.min(8192, pow2(0.17 * sr)), Lh0 = Math.min(Lh, pow2(0.04 * sr));
    const d = lag - Math.round(0.0015 * sr);
    const W = Math.max(256, Math.round(0.1 * sr));
    const maxT = Math.round(TRAIN_S * sr);                         // Trainingsfenster je Abschnitt: die jüngsten 12 s
    for (const sg of segs) {
      sg.W = W;
      sg.per = sg.circ && sg.n <= maxT;
      sg.b = sg.n; sg.a = sg.per ? 0 : Math.max(0, sg.n - maxT);
      const nb = Math.ceil(sg.n / W);
      sg.w = new Float64Array(nb);
      // Erster Durchgang: nur der Vorlauf (dort spielt man meist nicht); ohne Vorlauf alles
      for (let k = 0; k < nb; k++) sg.w[k] = !hasPre || sg !== rec || (rt0 > 0 && (k + 1) * W <= rt0) ? 1 : 0;
      let any = false;
      for (let k = Math.floor(sg.a / W); k < nb; k++) if (sg.w[k] > 0) { any = true; break; }
      sg.any = any;
      const n = sg.b - sg.a;
      sg.M = Lh;
      sg.xw = new Float32Array(n); sg.cx(sg.xw, 0, sg.a, n);
      sg.rw = new Float32Array(n + Lh); sg.cr(sg.rw, 0, sg.a - Lh - d, n + Lh);
      // Blöcke mit (fast) stummem Mikrofon, während die Wiedergabe läuft (Mikrofon aus, Unterbrechung):
      // zählen nie – sie würden das Filter Richtung null ziehen
      const ex = new Float64Array(nb), er = new Float64Array(nb);
      for (let i0 = 0; i0 < n; i0 += 65536) { blockEnergy(sg.xw, sg.rw, Lh, sg.a, W, i0, Math.min(n, i0 + 65536), ex, er); yield; }
      sg.dead = new Uint8Array(nb);
      for (let k = 0; k < nb; k++) if (er[k] > 0 && ex[k] < 1e-9 * er[k]) { sg.dead[k] = 1; sg.w[k] = 0; }
      yield;
    }
    const uniform = () => { for (const sg of segs) for (let k = 0; k < sg.w.length; k++) sg.w[k] = sg.dead[k] ? 0 : 1; };
    if (!segs.some((sg) => sg.any)) uniform();                    // Vorlauf liegt außerhalb des Fensters
    let h = null;
    const passes = [Lh0, Lh0, Lh];
    for (let it = 0; it < passes.length; it++) {
      const last = it === passes.length - 1;
      const cr = yield* corrSteps(segs, passes[it]);
      const hh = yield* levinsonSteps(cr.R, cr.C, 1e-4);
      if (!hh) {
        if (h) break;
        if (it === 0 && hasPre && !segs.retried) { segs.retried = true; uniform(); it--; continue; } // Vorlauf ohne Wiedergabe
        return null;
      }
      h = hh;
      if (last) break;
      // Rest je Block → Gewicht
      const s2all = [], rall = [];
      for (const sg of segs) {
        const a = sg.a, n = sg.b - a, e = sg.e || (sg.e = new Float32Array(n)), xw = sg.xw, rw = sg.rw, M = sg.M;
        yield* convSteps((dst, o, u, k) => dst.set(rw.subarray(u - a + M, u - a + M + k), o), h, a, sg.b, e);
        const nb = sg.w.length, s2 = new Float64Array(nb), e2 = new Float64Array(nb), cnt = new Float64Array(nb);
        for (let i0 = 0; i0 < n; i0 += 65536) { blockSums(xw, e, a, W, i0, Math.min(n, i0 + 65536), s2, e2, cnt); yield; }
        for (let k = 0; k < nb; k++) {
          if (cnt[k] > 0 && !sg.dead[k]) { s2[k] /= cnt[k]; e2[k] /= cnt[k]; s2all.push(s2[k]); } else { s2[k] = -1; e2[k] = 0; }
        }
        sg.s2 = s2; sg.e2 = e2;
        yield;
      }
      if (!s2all.length) break;
      // Ausreißer (eigenes Spiel): Rest weit über dem, was die Schätzung in reinen Echo-Blöcken übrig
      // lässt (τ: 20. Perzentil von Rest/Echo). Solche Blöcke zählen kaum; alle anderen voll – also
      // nicht nach Lautstärke gewichten, sonst passt das Filter vor allem auf leise Stellen.
      let emx = 0;
      for (const sg of segs) for (let k = 0; k < sg.w.length; k++) if (sg.s2[k] >= 0 && sg.e2[k] > emx) emx = sg.e2[k];
      for (const sg of segs) for (let k = 0; k < sg.w.length; k++) if (sg.s2[k] >= 0 && sg.e2[k] > 1e-3 * emx) rall.push(sg.s2[k] / sg.e2[k]);
      s2all.sort((u, v) => u - v);
      rall.sort((u, v) => u - v);
      const nfl = s2all[Math.floor(0.1 * (s2all.length - 1))] + 1e-20;
      const tau = rall.length ? rall[Math.floor(0.2 * (rall.length - 1))] : 0;
      for (const sg of segs) for (let k = 0; k < sg.w.length; k++) {
        const v = sg.s2[k];
        sg.w[k] = v >= 0 ? 1 / (1 + v / (4 * (tau * sg.e2[k] + nfl))) : 0;
      }
    }
    let erle = null;
    if (score) {
      // Güte: Unterdrückung in den Blöcken, die die Schätzung als „ohne eigenes Spiel“ gewichtet hat
      const sum = [0, 0];
      for (const sg of segs) {
        const a = sg.a, n = sg.b - a, e = sg.e || (sg.e = new Float32Array(n)), xw = sg.xw, rw = sg.rw, M = sg.M;
        yield* convSteps((dst, o, u, k) => dst.set(rw.subarray(u - a + M, u - a + M + k), o), h, a, sg.b, e);
        for (let i0 = 0; i0 < n; i0 += 65536) { scoreSums(xw, e, sg.w, a, W, i0, Math.min(n, i0 + 65536), sum); yield; }
      }
      const ex = sum[0], ey = sum[1];
      erle = ey > 0 ? 10 * Math.log10(ex / ey) : ex > 0 ? 60 : 0;
    }
    for (const sg of segs) { sg.xw = null; sg.rw = null; sg.e = null; }
    return { h, d, lag, sig, erle };
  }

  /**
   * Echo der Wiedergabe aus einer neuen Schicht herausrechnen – als Generator, der in kleinen
   * Portionen im Hauptthread läuft. m: { buf, ref, pos0, n, sr, xf, pm, pr, pc }: Kopien der Schicht
   * und der während der Aufnahme mitgeschriebenen Wiedergabe (gleiche Positionen, gleiche Blenden),
   * dazu der Vorlauf (pm, pr): Mikrofon und Wiedergabe der Sekunden vor der Aufnahme – darin klingt
   * meist nur der Loop aus dem Lautsprecher. pc: Der Vorlauf endet genau am Aufnahmebeginn.
   *   1. Verzögerung Wiedergabe → Mikrofon per GCC-PHAT. Ohne klares Echo bleibt alles unverändert.
   *   2. Weg Lautsprecher → Raum → Mikrofon als FIR (bis ~170 ms, erfasst auch Nachhall) nach der
   *      Methode der kleinsten Quadrate (Toeplitz, Levinson). Den Anfang macht der Vorlauf; danach
   *      werden Abschnitte mit eigenem Spiel schrittweise herausgewichtet (iterativ neu gewichtet).
   *   3. Echo = Wiedergabe ⊛ FIR, je Frequenzband und Abschnitt abziehen (subtractSteps).
   * Ergebnis: null oder { buf, q, erle, lag, sig, h, d }. buf ist die bereinigte Schicht (m.buf,
   * in place), q die Echo-Kopplung in der Messgröße der Klangerkennung (−1 = unbekannt), h/d der
   * geschätzte Weg (Filter ab Verzögerung d, in Samples relativ zur Zeitachse der Aufnahme).
   */
  function* echoSteps(m) {
    const sr = +m.sr, X = m.buf, RF = m.ref;
    if (!(X instanceof Float32Array) || !(RF instanceof Float32Array) || RF.length !== X.length || !(sr >= 8000)) return null;
    const len = X.length, N = Math.min(len, Math.max(0, Math.floor(+m.n) || 0));
    if (N < Math.round(0.75 * sr)) return null;                   // zu kurz für eine verlässliche Schätzung
    // Ganze Runde zyklisch nur mit Loop – ohne Loop lief vor dem Anfang nicht das Ende der Aufnahme (m.lin)
    const full = N >= len && !m.lin, pos0 = mod(Math.floor(+m.pos0) || 0, len);
    const PM = m.pm instanceof Float32Array && m.pr instanceof Float32Array && m.pm.length === m.pr.length && m.pm.length >= sr ? m.pm : null;
    const PR = PM ? m.pr : null, P = PM ? PM.length : 0;

    // Abschnitte: Vorlauf (linear) und Aufnahme (zyklisch, wenn eine ganze Runde aufgenommen wurde).
    // Schließt der Vorlauf nahtlos an eine kürzere Aufnahme an, bilden beide einen Abschnitt.
    const segs = [];
    let rec, rt0 = 0;                                              // Aufnahme beginnt im Abschnitt rec bei t = rt0
    let cs = null, c0 = 0;                                         // Abschnitt für die Echo-Berechnung, falls nicht rec
    const preSeg = () => segment(P, false, [{ s: 0, n: P, src: PM, off: 0 }], [{ s: 0, n: P, src: PR, off: 0 }]);
    if (full) {
      rec = segment(len, true, [{ s: 0, n: len, src: X, off: pos0 }], [{ s: 0, n: len, src: RF, off: pos0 }]);
      if (PM) segs.push(preSeg());
      segs.push(rec);
    } else if (PM && m.pc === true) {
      const both = segment(P + N, false, [{ s: 0, n: P, src: PM, off: 0 }, { s: P, n: N, src: X, off: pos0 }],
        [{ s: 0, n: P, src: PR, off: 0 }, { s: P, n: N, src: RF, off: pos0 }]);
      if (P + N <= Math.round(TRAIN_S * sr)) { rt0 = P; rec = both; segs.push(rec); }
      else {
        // Lange Aufnahme: Im gemeinsamen Abschnitt fiele der Vorlauf aus dem Trainingsfenster – also getrennt
        // schätzen, das Echo aber über den gemeinsamen Abschnitt berechnen (der Anfang braucht die Wiedergabe davor)
        segs.push(preSeg());
        rec = segment(N, false, [{ s: 0, n: N, src: X, off: pos0 }], [{ s: 0, n: N, src: RF, off: pos0 }]);
        segs.push(rec);
        cs = both; c0 = P;
      }
    } else {
      if (PM) segs.push(preSeg());
      rec = segment(N, false, [{ s: 0, n: N, src: X, off: pos0 }], [{ s: 0, n: N, src: RF, off: pos0 }]);
      segs.push(rec);
    }

    // 1) + 2) Verzögerung und Weg
    const fit = yield* fitSteps(segs, rec, rt0, P >= sr, sr, false);
    if (!fit) return null;
    const h = fit.h, d = fit.d, lag = fit.lag, sig = fit.sig;

    // 3) Echo der Aufnahme berechnen
    const ech = new Float32Array(N);
    if (!cs) { cs = rec; c0 = rt0; }
    yield* convSteps((dst, o, u, k) => cs.cr(dst, o, u - d, k), h, c0, c0 + N, ech);
    if (!full) {
      // Die Aufnahme ist an ihren Rändern ein- und ausgeblendet – das Echo darin ebenso. Ohne diese
      // Blende würde bei ungenauer Latenz am Rand ungeblendetes Echo abgezogen (Knacks).
      const XF = Math.max(1, Math.floor(+m.xf) || Math.round(0.008 * sr));
      for (let t = 0; t < XF && t < N; t++) { ech[t] *= t / XF; ech[N - 1 - t] *= (t + 1) / XF; }
    }

    // 4) Abziehen (je Band und Abschnitt geprüft); sonst bleibt die Schicht unverändert
    const sub = yield* subtractSteps(X, pos0, N, ech, sr, full);
    if (!sub) return null;
    const q = yield* echoQ(ech, RF, pos0, N, full, Math.round(0.008 * sr) - lag, sr);
    return { buf: X, q, erle: sub.erle, lag, sig, h: Float32Array.from(h), d };
  }

  /**
   * Weg Lautsprecher → Mikrofon nur aus einem Schnappschuss der Wiedergabe schätzen – für die Klangerkennung,
   * solange es noch keine Echo-Analyse einer Schicht gibt. m: { pm, pr, sr }: Mikrofon und Wiedergabe auf
   * derselben Zeitachse. Ergebnis: null oder { h, d, lag, sig, erle } (erle: Unterdrückung ohne eigenes Spiel).
   */
  function* firSteps(m) {
    const sr = +m.sr, PM = m.pm, PR = m.pr;
    if (!(PM instanceof Float32Array) || !(PR instanceof Float32Array) || PM.length !== PR.length || !(sr >= 8000) || PM.length < 2 * sr) return null;
    const P = PM.length, sg = segment(P, false, [{ s: 0, n: P, src: PM, off: 0 }], [{ s: 0, n: P, src: PR, off: 0 }]);
    const fit = yield* fitSteps([sg], sg, 0, false, sr, true);
    if (!fit || !(fit.erle >= 6)) return null;                     // taugt nicht als Vorhersage
    return { h: Float32Array.from(fit.h), d: fit.d, lag: fit.lag, sig: fit.sig, erle: fit.erle };
  }

  /** Kopplung des geschätzten Echos in der Messgröße der Klangerkennung (99. Perzentil). */
  function* echoQ(ech, RF, pos0, N, full, la, sr) {
    const d = new Detect(sr), B = d.B, len = RF.length, b0 = d.b0, b1 = d.b1, a1 = d.a1, a2 = d.a2;
    d.win = d.winShort;
    let s1 = 0, s2 = 0, u1 = 0, u2 = 0, ei = 0, er = 0, k = 0, rmax = 0, nq = 0;
    const qs = new Float32Array(Math.floor(N / B) + 1);
    for (let t = 0; t < N; t++) {
      const s = ech[t];
      let u = t + la, r = 0;
      if (full) { u %= N; if (u < 0) u += N; }
      if (u >= 0 && u < N) { let p = pos0 + u; if (p >= len) p -= len; r = RF[p]; }
      const y = b0 * s + s1; s1 = b1 * s - a1 * y + s2; s2 = b0 * s - a2 * y;
      const z = b0 * r + u1; u1 = b1 * r - a1 * z + u2; u2 = b0 * r - a2 * z;
      ei += y * y; er += z * z;
      if (++k === B) {
        const E = ei / B, renv = d.envelope(er / B);
        rmax = Math.max(renv, rmax * d.decS);
        if (renv >= R_MIN && renv >= 0.1 * rmax) qs[nq++] = E / renv;
        ei = 0; er = 0; k = 0;
      }
      if ((t & 65535) === 65535) yield;
    }
    if (nq < 20) return -1;
    const a = qs.subarray(0, nq).sort();
    return a[Math.floor(0.99 * (nq - 1))];
  }

  G.LoopCore = LoopCore;
  G.LoopTools = {
    Limiter, analyzeCalib, calibAnalyze, renderMix, mixSteps, encodeWav, echoSteps, firSteps, fft, fftPlan, BINS, VMAX,
    EQ: { N: EQ_N, FMIN: EQ_FMIN, FMAX: EQ_FMAX, GMAX: EQ_GMAX, QMIN: EQ_QMIN, QMAX: EQ_QMAX, QMAX_SH: EQ_QMAX_SH, TYPES: EQ_TYPES, DEF: EQ_DEF },
    eqDefault, eqSanitize, eqFlat, eqSame, eqResponse, svfCoefs, EqProc,
  };

  // ───────────────────────── AudioWorklet-Registrierung ─────────────────────────
  if (typeof registerProcessor === 'function' && typeof AudioWorkletProcessor === 'function') {
    class LoopProcessor extends AudioWorkletProcessor {
      constructor() {
        super();
        const port = this.port;
        this.core = new LoopCore(sampleRate, (m, tr) => port.postMessage(m, tr || []));
        port.onmessage = (e) => this.core.handle(e.data);
      }
      process(inputs, outputs) {
        const ich = inputs[0];
        const out = outputs[0];
        this.core.process(ich && ich.length ? ich[0] : null, out[0], out.length > 1 ? out[1] : null, currentFrame, out[0].length);
        return true;
      }
    }
    registerProcessor('loop-processor', LoopProcessor);
  }
})(typeof globalThis !== 'undefined' ? globalThis : this);
