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
 *   Jede Spur besteht aus Schichten: die erste Aufnahme und jeder Overdub sind eigene
 *   Puffer gleicher Länge. Rückgängig/Wiederherstellen verschiebt nur eine Schicht
 *   (sofort, mit kurzer Blende), Schichten lassen sich einzeln stumm schalten.
 *
 * Echo herausrechnen
 *   Ohne Kopfhörer nimmt das Mikrofon die laufenden Schichten mit auf. Zu jeder neuen Aufnahme
 *   wird deshalb das tatsächlich abgespielte Signal mitgeschrieben. Nach der Aufnahme schätzt der
 *   Hauptthread daraus den Weg Lautsprecher → Raum → Mikrofon und zieht das Echo ab (echoSteps).
 *
 * Schichtlänge
 *   Ein Overdub ist höchstens eine Runde lang: Er endet automatisch ('stop'), oder jede weitere
 *   Runde ersetzt die vorige ('replace'; die Schicht ist währenddessen stumm).
 *
 * Start beim ersten Ton
 *   Ein Overdub wartet nach dem Tippen auf neuen Klang. Die Klangerkennung (Detect) vergleicht
 *   Eingang und Wiedergabe zeitgleich und unterscheidet so eigenes Spiel vom Lautsprecher-Echo.
 *
 * Echtzeit-Regel
 *   Nichts im Audio-Thread darf lange blockieren. Große Kopien laufen nativ (TypedArray.set)
 *   und portionsweise pro Audio-Block (Spur einsetzen, Zusammenführen, Wellenform, Export).
 *
 * Datenschutz: Dieser Code hat keinerlei Netzwerkzugriff. Audio existiert nur im Speicher.
 */
(function (G) {
  'use strict';

  const CB = 16;                      // Blockgröße für wachsende Speicher: 65536 Samples
  const CH = 1 << CB;
  const CM = CH - 1;
  const BINS = 200;                   // Auflösung der Wellenform-Vorschau
  const NT = 4;                       // Anzahl Spuren
  const CEIL = Math.pow(10, -1 / 20); // −1 dBFS
  const JOB_PEAKS = 16384;            // Samples pro Audio-Block für die Wellenform
  const JOB_COPY = 65536;             // Samples pro Audio-Block für Kopien
  const JOB_MERGE = 32768;            // Samples pro Audio-Block beim Zusammenführen
  const GUARD = 0.2;                  // s: Tippgeräusch direkt nach dem Antippen ignorieren
  const PRE = 0.03;                   // s: Vorlauf vor dem erkannten Einsatz (Anschlag bleibt erhalten)
  const K_ECHO = 4;                   // neuer Klang: 6 dB über dem erwarteten Echo (Rauschabstand
                                      // und Mindestpegel je nach Empfindlichkeit, siehe setSens)
  const C_DEF = 0.25;                 // Kopplung Lautsprecher → Mikrofon, solange nichts gelernt ist
  const R_MIN = 1e-5;                 // Wiedergabe-Energie, ab der sich die Kopplung lernen lässt

  const mod = (a, n) => { const r = a % n; return r < 0 ? r + n : r; };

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

    /** Block fertig: E = Eingangs-, R = Wiedergabe-Energie (nach Hochpass), xs = Startposition. */
    close(xs, E, R) {
      const renv = this.envelope(R);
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
    }

    /** Gelernte Kopplung (Infinity = noch unbekannt). */
    cLo() {
      let m = Infinity;
      for (let i = 0; i < 8; i++) if (this.pq[i] < m) m = this.pq[i];
      return m;
    }
  }

  class Track {
    constructor(i) { this.i = i; this.vol = 1; this.g = 0; this.fading = []; this.reset(); }
    reset() {
      this.layers = []; this.redo = [];
      this.len = 0; this.mult = 1; this.muted = false; this.state = 'empty';
      this.endAt = null;                            // Zeitachsen-Position des automatischen Rundenendes
    }
    /** Puffer der ersten Schicht (Grundaufnahme) – null, wenn die Spur leer ist. */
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
      this.autoStart = true;                        // Aufnahmen starten beim ersten Ton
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
      this.minNext = Math.round(0.1 * sr);
      this.maxLen = Math.round(180 * sr);           // max. 3 Minuten pro Aufnahme
      this.budget = 36e6;                           // max. Samples aller Schichten (≈ 144 MB)
      this.tracks = [];
      for (let i = 0; i < NT; i++) this.tracks.push(new Track(i));
      this.L = 0; this.origin = 0; this.playing = false;
      this.ops = []; this.open = null; this.uid = 0;
      this.jobs = [];
      this.lim = new Limiter(sr);
      this.mix = new Float32Array(4096);
      this.tmp = new Float32Array(4096);
      this.mEvery = Math.round(sr / 30); this.mCount = 0;
      this.pEvery = Math.round(sr * 0.12); this.pCount = 0;
      this.ipk = 0; this.rpk = 0; this.clips = 0; this.opk = 0;
      this.calib = null; this.trash = null;
      this.post({ type: 'ready', D: this.lim.D, sr });
    }

    // ───────────────────────── Nachrichten vom Hauptthread ─────────────────────────
    handle(m) {
      if (!m || typeof m !== 'object') return;
      const ti = m.t | 0;
      switch (m.type) {
        case 'tap': this.tap(ti, m.x); break;
        case 'play':
          for (const t of this.tracks) t.endAt = null;
          if (this.L > 0 && !this.playing) { this.startTransport(); this.emitState(); }
          break;
        case 'stop':
          for (const t of this.tracks) t.endAt = null;
          if (this.open) this.close(this.open, this.clampX(m.x), true);
          this.playing = false;
          this.emitState();
          break;
        case 'mute': {
          const t = this.tracks[ti];
          if (t && t.layers.length) { t.muted = !!m.v; this.emitState(); }
          break;
        }
        case 'lmute': {
          const t = this.tracks[ti];
          const ly = t && t.layers.find((l) => l.id === m.id);
          if (ly) { this.flush(t); ly.muted = !!m.v; this.emitState(); }
          break;
        }
        case 'vol': {
          const t = this.tracks[ti];
          if (t) t.vol = Math.max(0, Math.min(1.5, +m.v || 0));
          break;
        }
        case 'undo': this.undo(ti); break;
        case 'redo': this.redo(ti); break;
        case 'clear': this.clear(ti); break;
        case 'clearAll': this.clearAll(); break;
        case 'restore': this.restore(); break;
        case 'dropTrash': this.trash = null; break;
        case 'commit':
          // App wird verlassen: genau jetzt beenden (das Mikrofon schließt gleich)
          if (this.open) { this.close(this.open, this.f - 1, true); this.emitState(); }
          break;
        case 'config':
          if (m.rtl != null) this.rtl = Math.max(0, Math.min(Math.round(this.sr * 0.6), Math.round(+m.rtl) || 0));
          if (m.inGain != null) this.igT = Math.max(0, Math.min(16, +m.inGain || 0));
          if (m.monitor != null) this.monT = m.monitor ? 1 : 0;
          if (m.echo != null) this.echoOn = !!m.echo;
          if (m.dubEnd != null) this.dubEnd = m.dubEnd === 'replace' ? 'replace' : 'stop';
          if (m.autoStart != null) this.autoStart = !!m.autoStart;
          if (m.sens != null) this.setSens(m.sens);
          if (m.aligned != null) this.calOk = !!m.aligned;
          if (m.echoReset) { this.eT = null; this.cFir = -1; }   // anderes Mikrofon: neu lernen
          break;
        case 'echoFix': this.echoFix(ti, m); break;
        case 'echoInfo':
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

    /** Ein Tipp auf eine Spur: Bedeutung hängt vom aktuellen Zustand ab. */
    tap(ti, x) {
      const t = this.tracks[ti];
      if (!t) return;
      x = this.clampX(x);
      const op = this.open;
      if (op) {
        this.close(op, x);
        if (op.t === t) { this.emitState(); return; }
      } else if (this.playing && t.endAt !== null && x >= t.endAt - this.snapN(t) && x <= t.endAt + this.graceN(t)) {
        // Stopp-Tipp kurz nach dem automatischen Rundenende: gehört noch zur fertigen Schicht
        t.endAt = null;
        this.emitState();
        return;
      }
      t.endAt = null;
      if (!t.layers.length) {
        if (this.L > 0 && !this.playing) { this.startTransport(); x = this.origin; }
        this.startRec(t, x);
      } else if (!this.playing) {
        this.startTransport();
      } else if (t.muted) {
        t.muted = false;
      } else {
        this.startDub(t, x);
      }
      this.emitState();
    }

    startTransport() { this.playing = true; this.origin = this.f; }

    newLayer(len) {
      return { id: ++this.uid, buf: new Float32Array(len), muted: false, g: 1, peaks: new Float32Array(BINS), pdirty: false, merging: false, ver: 0, next: null, xf: 0, fixed: false, hold: false, until: 0 };
    }

    /** Jede Aufnahme merkt sich Latenz und Ursprung ihres Starts – spätere Änderungen verschieben nichts. */
    newOp(k, t, x) {
      return {
        k, t, x0: x, x1: Infinity, nx: x, rtl: this.rtl, org: this.origin, tape: null, first: false, buf: null, layer: null, tail: null, fill: null,
        ref: null, refTape: null, echoOk: true, ig: this.igT,
        arm: false, xa: x, xon: x, scan: x, ba: 0, bi: 0, hits: 0,                    // Warten auf den ersten Ton
        mode: '', end: Infinity, bak: null, bakR: null, rv: null, rk: 0, rvDone: 0,    // Rundenende
      };
    }

    startRec(t, x) {
      if (this.L > 0 && x < this.origin) x = this.origin;
      const op = this.newOp('rec', t, x);
      op.first = this.L === 0;
      if (this.autoStart) this.arm(op, x); else this.begin(op, x);
      this.ops.push(op); this.open = op;
    }

    /** Overdub: legt eine neue, leere Schicht an und nimmt in sie hinein auf. */
    startDub(t, x) {
      if (x < this.origin) x = this.origin;
      this.flush(t);
      if (!this.ensureRoom(t.len * (this.echoOn ? 2 : 1))) { this.event('full', t.i); return; }
      const ly = this.newLayer(t.len);
      t.layers.push(ly);
      const op = this.newOp('dub', t, x);
      op.buf = ly.buf; op.layer = ly; op.mode = this.dubEnd;
      if (this.echoOn) op.ref = new Float32Array(t.len);
      if (this.autoStart) this.arm(op, x); else this.begin(op, x);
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
        op.end = op.mode === 'stop' ? x + t.len : Infinity;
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

    /** Schwelle für neuen Klang in einem Block. */
    thr(c, R, N) {
      let p = K_ECHO * c * R;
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
      return c;
    }

    /** Wartende Aufnahme: neue Blöcke der Klangerkennung prüfen; mehrere Blöcke in Folge über der Schwelle starten. */
    scan(op) {
      const d = this.det, M = d.NB - 1;
      if (op.bi < d.nb - M) op.bi = d.nb - M;
      const c = this.coupling();
      for (; op.bi < d.nb; op.bi++) {
        const i = op.bi & M;
        if (d.bx[i] < op.scan) { op.hits = 0; continue; }
        if (d.bE[i] > this.thr(c, d.bR[i], d.bN[i])) {
          // Erste Schicht (kein Echo, aber Hantier-Geräusche): 3 Blöcke = 12 ms; Overdubs: 2 Blöcke
          const need = op.first ? 3 : 2;
          if (++op.hits >= need) { this.trigger(op, op.bi - need + 2, c); return; }
        } else op.hits = 0;
      }
    }

    /**
     * Einsatz erkannt. Der echte Beginn kann früher liegen – leiser Anschlag oder eigenes Spiel,
     * das anfangs von lauten Stellen des Loops verdeckt war. Deshalb rückwärts suchen, solange
     * eigener Klang erkennbar über Echo und Rauschen liegt (Lücken < 50 ms zählen nicht als
     * Pause), höchstens 1 s. Gestartet wird mit kurzem Vorlauf.
     */
    trigger(op, b, c) {
      const d = this.det, M = d.NB - 1;
      const lo = Math.max(op.ba, d.nb - M, b - Math.ceil(this.sr / d.B));
      const gap = Math.max(4, Math.round((0.05 * this.sr) / d.B));
      let j = b - 1, run = 0;
      for (let k = b - 2; k >= lo; k--) {
        const i = k & M;
        if (d.bx[i] < op.xa) break;
        const E = d.bE[i];
        if (E > 2 * c * d.bR[i] + 0.5 * this.kNoise * d.bN[i] && E > 0.5 * this.eMin) { j = k; run = 0; } else if (++run >= gap) break;
      }
      const xon = d.bx[j & M];
      let x0 = xon - Math.round(PRE * this.sr);
      if (x0 < op.xa) x0 = op.xa;
      this.begin(op, x0);
      op.xon = Math.max(xon, x0);                       // Einsatz: ab hier zählt die Looplänge
      this.emitState();
    }

    /** Eingang und Wiedergabe derselben Zeitachsen-Position an die Klangerkennung geben. */
    feedDetect(fEnd) {
      const d = this.det, rtl = this.rtl, D = this.lim.D, HM = this.HM, hist = this.hist, oh = this.ohist;
      const avail = fEnd - rtl;
      let x = this.dx;
      if (x > avail || x < avail - 65536) x = avail;     // nach Sprüngen (z. B. neue Latenz) neu ansetzen
      // Ist die Verzögerung bekannt (Messung oder Echo-Analyse), liegt die Schwelle eng am Echo
      const known = this.eT !== null || this.calOk;
      const lag = this.eT !== null ? D + this.eT - rtl : 0;
      const la = known ? this.LA2 - lag : Math.max(0, Math.min(this.LA, rtl - D));
      d.win = known ? d.winShort : d.winLong;
      const b0 = d.b0, b1 = d.b1, a1 = d.a1, a2 = d.a2, B = d.B;
      let s1 = d.s1, s2 = d.s2, u1 = d.u1, u2 = d.u2, ei = d.ei, er = d.er, k = d.k;
      for (; x < avail; x++) {
        const s = hist[(x + rtl) & HM] + 1e-20;          // winziger Gleichanteil: keine Denormals im Filter
        const ri = x + D + la;
        const r = (ri < fEnd ? oh[ri & HM] : 0) + 1e-20;
        const y = b0 * s + s1; s1 = b1 * s - a1 * y + s2; s2 = b0 * s - a2 * y;
        const z = b0 * r + u1; u1 = b1 * r - a1 * z + u2; u2 = b0 * r - a2 * z;
        ei += y * y; er += z * z;
        if (++k === B) { d.close(x + 1 - B, ei / B, er / B); ei = 0; er = 0; k = 0; }
      }
      d.s1 = s1; d.s2 = s2; d.u1 = u1; d.u2 = u2; d.ei = ei; d.er = er; d.k = k;
      this.dx = x;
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
        if (ly && ly.hold) ly.until = op.x1 - XF;                       // Ersatz-Runde bleibt bis zu ihrem Ende stumm
        return true;
      }
      if (op.first) {
        // Erster Loop: definiert die Grundlänge – gezählt ab dem Einsatz (xon), damit der Vorlauf
        // vor dem ersten Ton den Loop nicht verlängert. Der Rest der Latenz-Verzögerung wird
        // nachträglich eingesammelt, dazu ein kurzer Nachlauf für die nahtlose Loop-Blende.
        const L = x - op.xon;
        if (L < this.minFirst) { this.cancel(op); this.event('short', t.i); return false; }
        this.L = L; this.origin = op.x0; this.playing = true;
        const ly = this.newLayer(L);
        t.layers = [ly]; t.redo = []; t.len = L; t.mult = 1; t.state = 'play'; t.g = 0;
        op.buf = ly.buf; op.layer = ly; op.tail = new Float32Array(XF); op.org = op.x0; op.x1 = op.x0 + L + XF;
        this.startFill(op, 0);
        return true;
      }
      // Weitere Spur: Länge rastet auf ein Vielfaches des ersten Loops ein.
      const d = x - op.xon;
      if (d < this.minNext) { this.cancel(op); this.event('short', t.i); return false; }
      const L = this.L;
      let k = Math.max(1, Math.round(d / L));
      const kmax = Math.max(1, Math.floor(this.maxLen / L));
      if (k > kmax) k = kmax;
      const len = k * L, ly = this.newLayer(len);
      t.layers = [ly]; t.redo = []; t.len = len; t.mult = k; t.state = 'play'; t.g = 0;
      op.buf = ly.buf; op.layer = ly; op.x1 = Math.max(x, op.nx) + XF;
      this.startFill(op, mod(op.x0 - op.org, len));
      return true;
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
      let start = mod(mod(this.f - this.origin, len) - off, len);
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
    }

    /** Ohne jeden Inhalt gibt es auch keine Grundlänge mehr. */
    maybeReset() {
      if (this.open || this.tracks.some((x) => x.layers.length)) return;
      this.L = 0; this.playing = false; this.ops.length = 0;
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
      if (op.k === 'rec' && op.first && op.tail) {
        // Nahtlose Loop-Blende: Nachlauf (Fortsetzung des Endes) in den Anfang überblenden.
        const b = op.buf, tail = op.tail, XF = tail.length, n = Math.min(XF, b.length);
        for (let j = 0; j < n; j++) {
          const a = ((j + 0.5) / XF) * (Math.PI / 2);
          b[j] = b[j] * Math.sin(a) + tail[j] * Math.cos(a);
        }
      }
      if (ly && t.layers.indexOf(ly) >= 0) {
        if (op.first || op.mode === 'replace') this.queuePeaks(t, ly); else this.sendPeaks(t, ly);
        if (op.ref && op.echoOk && this.echoOn && !op.first) {
          const len = ly.buf.length, la = Math.max(0, Math.min(this.LA, op.rtl - this.lim.D));
          this.jobs.push({ kind: 'echo', t, ly, src: ly.buf, dst: new Float32Array(len), ref: op.ref, pos0: mod(op.x0 - op.org, len), n: op.nx - op.x0, ver: ly.ver, ig: op.ig, la, rtl: op.rtl, xf: this.XF, done: 0 });
        }
      }
      op.ref = null; op.bak = null; op.bakR = null;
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
      const ly = t.layers.find((l) => l.id === m.id) || t.redo.find((l) => l.id === m.id);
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

    /** Letzte Schicht entfernen (sofort, mit kurzer Ausblende). Ohne Overdubs: Spur löschen. */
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
      if (t.layers.length <= 1) { this.clear(ti); this.event('cleared', ti); return; }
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
      if (fi >= 0) t.fading.splice(fi, 1); else ly.g = 0;
      t.layers.push(ly);
      this.sendPeaks(t, ly);
      this.emitState();
    }

    snap(t) {
      return { layers: t.layers, redo: t.redo, len: t.len, mult: t.mult, muted: t.muted, vol: t.vol };
    }

    apply(t, d) {
      t.layers = d.layers; t.redo = d.redo; t.len = d.len; t.mult = d.mult; t.muted = d.muted; t.vol = d.vol;
      t.fading = t.fading.filter((ly) => d.layers.indexOf(ly) < 0);
      for (const ly of t.layers) ly.hold = false;
      t.state = 'play'; t.g = 0; t.endAt = null;
      for (const ly of t.layers) this.sendPeaks(t, ly);
    }

    /** Spur löschen – die Schichten blenden kurz aus statt hart abzubrechen. */
    clear(ti) {
      const t = this.tracks[ti];
      if (!t) return;
      this.flush(t);
      this.finishOpsOf(t);                              // laufende Aufnahme sauber abschließen (wiederherstellbar)
      this.jobs = this.jobs.filter((j) => !(j.kind === 'echo' && j.t === t));
      if (t.layers.length) this.trash = { kind: 'track', ti, d: this.snap(t), L: this.L, playing: this.playing };
      for (const ly of t.layers) t.fading.push(ly);
      t.reset();
      this.maybeReset();
      this.emitState();
    }

    clearAll() {
      this.flush(null);
      for (const t of this.tracks) this.finishOpsOf(t);
      const any = this.tracks.some((t) => t.layers.length);
      this.ops.length = 0; this.open = null;
      this.jobs = this.jobs.filter((j) => j.kind === 'export');
      if (any) this.trash = { kind: 'all', d: this.tracks.map((t) => (t.layers.length ? this.snap(t) : null)), L: this.L, playing: this.playing };
      for (const t of this.tracks) { for (const ly of t.layers) t.fading.push(ly); t.reset(); }
      this.L = 0; this.playing = false;
      this.emitState();
    }

    restore() {
      const tr = this.trash;
      this.trash = null;
      if (!tr) return;
      if (tr.kind === 'track') {
        const t = this.tracks[tr.ti];
        const busy = t.layers.length || this.ops.some((o) => o.t === t) || (this.open && !this.L);
        if (busy || (this.L && this.L !== tr.L)) { this.event('restoreFail', tr.ti); return; }
        if (!this.L) { this.L = tr.L; if (tr.playing) this.startTransport(); }
        this.apply(t, tr.d);
      } else {
        if (this.tracks.some((t) => t.layers.length) || this.ops.length) { this.event('restoreFail', -1); return; }
        this.L = tr.L;
        tr.d.forEach((d, i) => { if (d) this.apply(this.tracks[i], d); });
        if (tr.playing) this.startTransport();
      }
      this.emitState();
    }

    // ───────────────────────── Speicher ─────────────────────────
    memUsed() {
      let s = 0;
      const count = (arr) => { for (const ly of arr) s += ly.buf.length; };
      for (const t of this.tracks) { count(t.layers); count(t.redo); }
      if (this.trash) for (const d of this.trash.kind === 'track' ? [this.trash.d] : this.trash.d) if (d) { count(d.layers); count(d.redo); }
      for (const j of this.jobs) if (j.kind === 'merge') s -= j.b.buf.length; // wird gleich frei
      return s;
    }

    /**
     * Platz für eine neue Schicht schaffen: erst Wiederherstellbares verwerfen, dann die
     * ältesten hörbaren Schichten einer Spur im Hintergrund zusammenführen.
     */
    ensureRoom(need) {
      if (this.memUsed() + need <= this.budget) return true;
      for (const t of this.tracks) t.redo.length = 0;
      this.trash = null;
      let used = this.memUsed();
      while (used + need > this.budget) {
        let best = null;
        for (const t of this.tracks) {
          for (let k = 0; k + 1 < t.layers.length; k++) {
            const a = t.layers[k], b = t.layers[k + 1];
            if (a.muted || b.muted || a.merging || b.merging || a.next || b.next) continue;
            if (this.ops.some((o) => o.layer === a || o.layer === b)) continue;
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
      this.jobs.push({ kind: 'merge', t, a, b, start, done: 0 });
      this.event('merged', t.i);
    }

    // ───────────────────────── Hintergrund-Aufträge (portionsweise) ─────────────────────────
    runJobs(all) {
      for (let k = 0; k < this.jobs.length; k++) {
        if (this.stepJob(this.jobs[k], all)) { this.jobs.splice(k, 1); k--; }
      }
    }

    /** Laufende Einsetz- und Zusammenführ-Aufträge einer Spur sofort abschließen (selten nötig). */
    flush(t) {
      for (let k = 0; k < this.jobs.length; k++) {
        const j = this.jobs[k];
        if ((j.kind === 'fill' || j.kind === 'merge') && (!t || j.t === t)) { this.stepJob(j, true); this.jobs.splice(k, 1); k--; }
      }
    }

    stepJob(j, all) {
      if (j.kind === 'fill') return this.fillStep(j, all ? Infinity : JOB_COPY);
      if (j.kind === 'merge') return this.mergeStep(j, all ? Infinity : JOB_MERGE);
      if (j.kind === 'peaks') return this.peaksStep(j, all ? Infinity : JOB_PEAKS);
      if (j.kind === 'export') return this.exportStep(j, all ? Infinity : JOB_COPY);
      if (j.kind === 'echo') return this.echoStep(j, all ? Infinity : JOB_COPY);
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

    /** Schicht b in Schicht a verschieben (Summe bleibt in jedem Moment gleich), dann b entfernen. */
    mergeStep(j, budget) {
      const t = j.t, A = j.a, B = j.b;
      if (t.layers.indexOf(A) < 0 || t.layers.indexOf(B) < 0) { A.merging = B.merging = false; return true; }
      const a = A.buf, b = B.buf, len = a.length;
      while (budget > 0 && j.done < len) {
        let p = j.start + j.done;
        if (p >= len) p -= len;
        const m = Math.min(len - p, len - j.done, budget), e = p + m;
        for (let i = p; i < e; i++) a[i] += b[i];
        b.fill(0, p, e);
        j.done += m; budget -= m;
      }
      if (j.done < len) return false;
      t.layers.splice(t.layers.indexOf(B), 1);
      A.merging = B.merging = false;
      A.ver++;
      this.queuePeaks(t, A);
      this.emitState();
      return true;
    }

    queuePeaks(t, ly) {
      this.jobs = this.jobs.filter((j) => !(j.kind === 'peaks' && j.ly === ly));
      this.jobs.push({ kind: 'peaks', t, ly, buf: ly.buf, k: 0, acc: new Float32Array(BINS) });
    }

    peaksStep(j, budget) {
      const b = j.buf;
      if (j.t.layers.indexOf(j.ly) < 0) return true;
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
      this.post({ type: 'echo', t: j.t.i, id: j.ly.id, ver: j.ver, buf: j.dst, ref: j.ref, pos0: j.pos0, n: j.n, sr: this.sr, ig: j.ig, la: j.la, rtl: j.rtl, xf: j.xf }, [j.dst.buffer, j.ref.buffer]);
      return true;
    }

    exportData() {
      this.flush(null);
      const items = [];
      this.tracks.forEach((t, ti) => {
        for (const ly of t.layers) if (!ly.muted) items.push({ ti, src: ly.buf, dst: new Float32Array(ly.buf.length), done: 0 });
      });
      const meta = this.tracks.map((t) => ({ len: t.len, vol: t.vol, muted: t.muted }));
      this.jobs.push({ kind: 'export', items, meta, L: this.L });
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
      const tracks = j.meta.map((m, ti) => {
        const layers = j.items.filter((it) => it.ti === ti).map((it) => it.dst);
        return layers.length ? { layers, len: m.len, vol: m.vol, muted: m.muted } : null;
      });
      this.post({ type: 'export', L: j.L, sr: this.sr, tracks }, transfer);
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
      this.ig = ig; this.ipk = ipk; this.rpk = rpk; this.clips = clips;

      // 2) Portionsweise Aufträge (laufen der Abspielposition voraus)
      if (this.jobs.length) this.runJobs(false);

      // 3) Aufnahmen und Overdubs (mit Latenzausgleich aus der Historie)
      if (this.ops.length) {
        const ops = this.ops.slice();
        for (let k = 0; k < ops.length; k++) this.runOp(ops[k], fEnd, f);
      }

      // 4) Wiedergabe: alle Schichten aller Spuren, synchron zum gemeinsamen Ursprung
      let mix = this.mix, tmp = this.tmp;
      if (mix.length < n) { mix = this.mix = new Float32Array(n); tmp = this.tmp = new Float32Array(n); }
      mix.fill(0, 0, n);
      const playing = this.playing, origin = this.origin;
      for (let k = 0; k < this.ops.length; k++) {
        // „Neu aufnehmen“: Ab Runde 2 ist die Schicht stumm – man hört die vorige Runde nicht mit
        const op = this.ops[k], ly = op.layer;
        if (op.mode === 'replace' && !op.arm && ly && this.open === op && !ly.hold && fEnd > op.x0 + op.t.len) { ly.hold = true; ly.until = Infinity; }
      }
      for (let ti = 0; ti < NT; ti++) {
        const t = this.tracks[ti];
        const active = t.layers.length > 0;
        if (!active && !t.fading.length) { t.g = 0; continue; }
        const target = playing && active && t.state !== 'rec' && !t.muted ? t.vol : 0;
        let g = t.g;
        if (g === 0 && target === 0) {
          for (const ly of t.layers) { if (ly.hold && f >= ly.until) ly.hold = false; ly.g = ly.muted || ly.hold ? 0 : 1; if (ly.next) this.swapNow(ly); }
          for (const ly of t.fading) if (ly.next) this.swapNow(ly);
          t.fading.length = 0;
          for (const ly of t.layers) if (ly.fixed) { ly.fixed = false; this.queuePeaks(t, ly); }
          continue;
        }
        tmp.fill(0, 0, n);
        for (const ly of t.layers) {
          if (ly.hold && f >= ly.until) ly.hold = false;
          this.mixLayer(ly, ly.muted || ly.hold ? 0 : 1, tmp, f, n, origin);
        }
        for (let k = 0; k < t.fading.length; k++) {
          const ly = t.fading[k];
          this.mixLayer(ly, 0, tmp, f, n, origin);
          if (ly.g === 0) { t.fading.splice(k, 1); k--; }
        }
        for (let i = 0; i < n; i++) { g += (target - g) * sm; mix[i] += tmp[i] * g; }
        t.g = Math.abs(g - target) < 1e-5 ? target : g;
        for (const ly of t.layers) if (ly.fixed) { ly.fixed = false; this.queuePeaks(t, ly); }
      }

      // 5) Messsignal für die Latenz-Kalibrierung
      if (this.calib) this.runCalib(mix, f, n);

      // 6) Mithören (direkt, ohne Verzögerung)
      let mon = this.mon;
      const monT = this.monT;
      if (mon > 0 || monT > 0) {
        for (let i = 0; i < n; i++) { mon += (monT - mon) * sm; mix[i] += hist[(f + i) & HM] * mon; }
        this.mon = monT === 0 && mon < 1e-4 ? 0 : mon;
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
      this.det.setLearn(!rec && live > 0 && this.monT === 0 && this.mon === 0); // ohne Mikrofon-Signal nichts lernen
      this.feedDetect(fEnd);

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

    /** Eine Schicht in den Spur-Zwischenpuffer mischen, Verstärkung weich zum Ziel führen. */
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
        for (let i = 0; i < n; i++) { tmp[i] += b[p]; if (++p === len) p = 0; }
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
        open: o ? { t: o.t.i, k: o.k, x0: o.x0, first: !!o.first, id: o.layer ? o.layer.id : 0, arm: !!o.arm, mode: o.mode, end: o.end < Infinity ? o.end : 0 } : null,
        tracks: this.tracks.map((t) => ({
          s: t.state, len: t.len, mult: t.mult, muted: t.muted, vol: t.vol,
          layers: t.layers.map((l) => ({ id: l.id, muted: l.muted })),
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

  const gcd = (a, b) => { while (b) { const t = a % b; a = b; b = t; } return a; };

  /** Rendert eine nahtlose Periode des Mixes (inkl. Limiter, damit nichts übersteuert). */
  function renderMix(tracks, L, sr, maxSec) {
    const bufsOf = (t) => (t.layers ? t.layers : t.buf ? [t.buf] : []);
    const act = tracks.filter((t) => t && !t.muted && t.vol > 0 && bufsOf(t).length);
    if (!act.length || !L) return null;
    let m = 1;
    for (const t of act) { const k = Math.max(1, Math.round(t.len / L)); m = (m / gcd(m, k)) * k; }
    const cap = Math.max(L, Math.floor((maxSec * sr) / L) * L);
    const period = Math.min(m * L, cap);
    const mix = new Float32Array(period);
    for (const t of act) {
      const len = t.len, v = t.vol;
      for (const b of bufsOf(t)) {
        let p = 0;
        for (let i = 0; i < period; i++) { mix[i] += b[p] * v; if (++p === len) p = 0; }
      }
    }
    const lim = new Limiter(sr), D = lim.D, out = new Float32Array(period);
    for (let pass = 0; pass < 2; pass++) {
      for (let i = 0; i < period; i++) {
        let y = lim.run(mix[i]);
        if (pass) { if (y > 1) y = 1; else if (y < -1) y = -1; out[mod(i - D, period)] = y; }
      }
    }
    return out;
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

  /**
   * Echo der Wiedergabe aus einer neuen Schicht herausrechnen – als Generator, der in kleinen
   * Portionen im Hauptthread läuft. m: { buf, ref, pos0, n, sr, la }: Kopien der Schicht und der
   * während der Aufnahme mitgeschriebenen Wiedergabe (gleiche Positionen, gleiche Blenden).
   *   1. Verzögerung Wiedergabe → Mikrofon per GCC-PHAT. Ohne klares Echo bleibt alles unverändert.
   *   2. Übertragungsweg als FIR (~43 ms) im Frequenzbereich schätzen. Ein zweiter Durchgang
   *      gewichtet Blöcke und Bänder, in denen eigenes Spiel leise ist, stärker; unsichere
   *      Anteile schrumpfen.
   *   3. Echo = Wiedergabe ⊛ FIR abziehen – nur in Abschnitten, in denen das die Energie senkt.
   * Ergebnis: null oder { buf, q, erle }. buf ist die bereinigte Schicht (m.buf, in place),
   * q die Echo-Kopplung in der Messgröße der Klangerkennung (−1 = unbekannt).
   */
  function* echoSteps(m) {
    const sr = +m.sr, X = m.buf, RF = m.ref;
    if (!(X instanceof Float32Array) || !(RF instanceof Float32Array) || RF.length !== X.length || !(sr >= 8000)) return null;
    const len = X.length, N = Math.min(len, Math.max(0, Math.floor(+m.n) || 0));
    if (N < Math.round(0.75 * sr)) return null;                   // zu kurz für eine verlässliche Schätzung
    const full = N >= len, pos0 = mod(Math.floor(+m.pos0) || 0, len);

    // 1) Verzögerung per GCC-PHAT (Zeit t = 0 ist der Aufnahmebeginn)
    const NG = pow2(0.34 * sr), HG = NG >> 1, pg = fftPlan(NG), wg = hann(NG);
    let re = new Float64Array(NG), im = new Float64Array(NG);
    const cr = new Float64Array(HG + 1), ci = new Float64Array(HG + 1), cq = new Float64Array(HG + 1);
    for (const s0 of frameStarts(N, NG, HG, full, 120)) {
      for (let i = 0; i < NG; i++) {
        let t = s0 + i; if (t >= N) t -= N;
        let p = pos0 + t; if (p >= len) p -= len;
        const w = wg[i];
        re[i] = X[p] * w; im[i] = RF[p] * w;
      }
      fft(re, im, pg, false);
      for (let k = 0; k <= HG; k++) {
        const nk = (NG - k) & (NG - 1);
        const xr = 0.5 * (re[k] + re[nk]), xi = 0.5 * (im[k] - im[nk]);
        const rr = 0.5 * (im[k] + im[nk]), ri = 0.5 * (re[nk] - re[k]);
        cr[k] += xr * rr + xi * ri; ci[k] += xi * rr - xr * ri; cq[k] += rr * rr + ri * ri;
      }
      yield;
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
    const sig = best / Math.sqrt(e2 / cnt);
    if (!(sig >= 7)) return null;                                     // kein klares Echo (z. B. Kopfhörer)
    yield;

    // 2) Übertragungsweg schätzen. Die Wiedergabe wird so verschoben, dass der Hauptpfad 0,5 ms
    //    nach Filterbeginn liegt (kleiner Versatz = geringer Fehler durch die Fensterung).
    //    Kurze, stark überlappende Blöcke: Im Mittel über viele Testsignale am genauesten.
    const Lh = pow2(0.04 * sr), NF = 2 * Lh, HB = NF >> 1, pf = fftPlan(NF), wf = hann(NF);
    const d0 = lag - Math.round(0.0005 * sr);
    const rs = (t) => {
      let u = t - d0;
      if (full) { u %= N; if (u < 0) u += N; } else if (u < 0 || u >= N) return 0;
      let p = pos0 + u; if (p >= len) p -= len;
      return RF[p];
    };
    const frames = frameStarts(N, NF, NF >> 2, full, 600), nf = frames.length;
    if (nf < 2) return null;
    re = new Float64Array(NF); im = new Float64Array(NF);
    const NBND = 8, band = new Uint8Array(HB + 1);
    for (let k = 0; k <= HB; k++) {
      const f = Math.max(100, (k * sr) / NF);
      band[k] = Math.min(NBND - 1, Math.floor((Math.log(f / 100) / Math.log(sr / 200)) * NBND));
    }
    const load = (s0) => {
      for (let i = 0; i < NF; i++) {
        let t = s0 + i; while (t >= N) t -= N;
        let p = pos0 + t; if (p >= len) p -= len;
        const w = wf[i];
        re[i] = X[p] * w; im[i] = rs(t) * w;
      }
      fft(re, im, pf, false);
    };
    let sxx, srr, sxr, sxi, wgt = null;
    for (let pass = 0; pass < 2; pass++) {
      if (pass === 1) {
        // Rest je Block und Band mit der ersten Schätzung → Gewicht = Kehrwert (eigenes Spiel leise = verlässlich)
        let mn = 0;
        for (let k = 0; k <= HB; k++) mn += srr[k];
        mn = 1e-3 * (mn / (HB + 1)) + 1e-30;
        const hr = new Float64Array(HB + 1), hq = new Float64Array(HB + 1);
        for (let k = 1; k < HB; k++) { hr[k] = sxr[k] / (srr[k] + mn); hq[k] = sxi[k] / (srr[k] + mn); }
        const E = new Float64Array(nf * NBND);
        for (let fi = 0; fi < nf; fi++) {
          load(frames[fi]);
          for (let k = 1; k < HB; k++) {
            const nk = NF - k;
            const xr = 0.5 * (re[k] + re[nk]), xi = 0.5 * (im[k] - im[nk]);
            const rr = 0.5 * (im[k] + im[nk]), ri = 0.5 * (re[nk] - re[k]);
            const er = xr - (hr[k] * rr - hq[k] * ri), ei = xi - (hr[k] * ri + hq[k] * rr);
            E[fi * NBND + band[k]] += er * er + ei * ei;
          }
          if ((fi & 7) === 7) yield;
        }
        wgt = new Float64Array(nf * NBND);
        const col = new Float64Array(nf);
        for (let b = 0; b < NBND; b++) {
          for (let fi = 0; fi < nf; fi++) col[fi] = E[fi * NBND + b];
          col.sort();
          const fl = 0.05 * col[nf >> 1] + 1e-30;
          for (let fi = 0; fi < nf; fi++) wgt[fi * NBND + b] = 1 / (E[fi * NBND + b] + fl);
        }
      }
      sxx = new Float64Array(HB + 1); srr = new Float64Array(HB + 1); sxr = new Float64Array(HB + 1); sxi = new Float64Array(HB + 1);
      for (let fi = 0; fi < nf; fi++) {
        load(frames[fi]);
        for (let k = 0; k <= HB; k++) {
          const nk = (NF - k) & (NF - 1);
          const xr = 0.5 * (re[k] + re[nk]), xi = 0.5 * (im[k] - im[nk]);
          const rr = 0.5 * (im[k] + im[nk]), ri = 0.5 * (re[nk] - re[k]);
          const g = wgt ? wgt[fi * NBND + band[k]] : 1;
          sxx[k] += g * (xr * xr + xi * xi); srr[k] += g * (rr * rr + ri * ri);
          sxr[k] += g * (xr * rr + xi * ri); sxi[k] += g * (xi * rr - xr * ri);
        }
        if ((fi & 7) === 7) yield;
      }
    }
    let mean = 0;
    for (let k = 0; k <= HB; k++) mean += srr[k];
    mean /= HB + 1;
    const eps = 1e-3 * mean + 1e-30, Keff = Math.max(1, nf);   // Schrumpfung: im Test über viele Signale am ausgewogensten
    re.fill(0); im.fill(0);
    for (let k = 1; k < HB; k++) {
      // Kleinste-Quadrate-Schätzung je Frequenz, geschrumpft um ihre geschätzte Unsicherheit
      const den = srr[k] + eps, hr = sxr[k] / den, hi = sxi[k] / den, h2 = hr * hr + hi * hi;
      const res = Math.max(0, sxx[k] - (sxr[k] * sxr[k] + sxi[k] * sxi[k]) / den);
      const w = h2 > 0 ? Math.max(0, 1 - res / (Keff * den * h2)) : 0;
      re[k] = hr * w; im[k] = hi * w;
      re[NF - k] = re[k]; im[NF - k] = -im[k];
    }
    fft(re, im, pf, true);
    const NC = 2 * Lh, pc = fftPlan(NC), tp = Math.floor(0.75 * Lh);
    const Hr = new Float64Array(NC), Hi = new Float64Array(NC);
    for (let i = 0; i < Lh; i++) Hr[i] = (re[i] / NF) * (i < tp ? 1 : 0.5 + 0.5 * Math.cos((Math.PI * (i - tp)) / (Lh - tp)));
    fft(Hr, Hi, pc, false);
    yield;

    // 3) Echo berechnen (Overlap-Save, zwei Blöcke je FFT)
    re = new Float64Array(NC); im = new Float64Array(NC);
    const ech = new Float32Array(N);
    for (let t0 = 0, nb = 0; t0 < N; t0 += 2 * Lh, nb++) {
      for (let i = 0; i < NC; i++) { re[i] = rs(t0 - Lh + i); im[i] = rs(t0 + i); }
      fft(re, im, pc, false);
      for (let k = 0; k < NC; k++) {
        const a = re[k], b = im[k];
        re[k] = a * Hr[k] - b * Hi[k]; im[k] = a * Hi[k] + b * Hr[k];
      }
      fft(re, im, pc, true);
      for (let i = 0; i < Lh; i++) {
        const ta = t0 + i, tb = t0 + Lh + i;
        if (ta < N) ech[ta] = re[Lh + i] / NC;
        if (tb < N) ech[tb] = im[Lh + i] / NC;
      }
      if ((nb & 7) === 7) yield;
    }
    if (!full) {
      // Die Aufnahme ist an ihren Rändern ein- und ausgeblendet – das Echo darin ebenso. Ohne diese
      // Blende würde bei ungenauer Latenz am Rand ungeblendetes Echo abgezogen (Knacks).
      const XF = Math.max(1, Math.floor(+m.xf) || Math.round(0.008 * sr));
      for (let t = 0; t < XF && t < N; t++) { ech[t] *= t / XF; ech[N - 1 - t] *= (t + 1) / XF; }
    }

    // 4) Nur abziehen, wo es hilft (Abschnitte à 0,25 s); sonst bleibt die Schicht unverändert
    const S = Math.max(256, Math.round(0.25 * sr)), ns = Math.ceil(N / S), keep = new Uint8Array(ns);
    let ex = 0, ey = 0;
    for (let g = 0; g < ns; g++) {
      let a = 0, b = 0;
      const e = Math.min(N, (g + 1) * S);
      for (let t = g * S; t < e; t++) {
        let p = pos0 + t; if (p >= len) p -= len;
        const v = X[p], y = v - ech[t];
        a += v * v; b += y * y;
      }
      ex += a;
      if (b <= a) { keep[g] = 1; ey += b; } else ey += a;
      if ((g & 3) === 3) yield;
    }
    const erle = ey > 0 ? 10 * Math.log10(ex / ey) : 60;
    if (!(erle >= 0.05)) return null;                              // nichts Nennenswertes zu entfernen
    yield;
    const RM = Math.max(1, Math.round(0.005 * sr));
    const kAt = (g) => (g < 0 ? keep[full ? ns - 1 : 0] : g >= ns ? keep[full ? 0 : ns - 1] : keep[g]);
    for (let t = 0; t < N; t++) {
      const g = (t / S) | 0, off = t - g * S, k = keep[g];
      let w = k;
      if (off < RM) { const kp = kAt(g - 1); if (kp !== k) w = kp + (k - kp) * (0.5 + off / (2 * RM)); }
      else { const to = Math.min(N, (g + 1) * S) - t; if (to <= RM) { const kn = kAt(g + 1); if (kn !== k) w = k + (kn - k) * (0.5 - to / (2 * RM)); } }
      if (w > 0) { let p = pos0 + t; if (p >= len) p -= len; X[p] -= w * ech[t]; }
      if ((t & 65535) === 65535) yield;
    }
    const q = yield* echoQ(ech, RF, pos0, N, full, Math.round(0.008 * sr) - lag, sr);
    return { buf: X, q, erle, lag, sig };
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
  G.LoopTools = { Limiter, analyzeCalib, calibAnalyze, renderMix, encodeWav, echoSteps, fft, fftPlan, BINS, NT };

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
