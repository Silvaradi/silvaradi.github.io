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

  class Track {
    constructor(i) { this.i = i; this.vol = 1; this.g = 0; this.fading = []; this.reset(); }
    reset() {
      this.layers = []; this.redo = [];
      this.len = 0; this.mult = 1; this.muted = false; this.state = 'empty';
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
          if (this.L > 0 && !this.playing) { this.startTransport(); this.emitState(); }
          break;
        case 'stop':
          if (this.open) this.close(this.open, this.clampX(m.x));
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
          if (this.open) { this.close(this.open, this.f - 1); this.emitState(); }
          break;
        case 'config':
          if (m.rtl != null) this.rtl = Math.max(0, Math.min(Math.round(this.sr * 0.6), Math.round(+m.rtl) || 0));
          if (m.inGain != null) this.igT = Math.max(0, Math.min(16, +m.inGain || 0));
          if (m.monitor != null) this.monT = m.monitor ? 1 : 0;
          break;
        case 'calib': this.calibStart(); break;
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
      }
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
      return { id: ++this.uid, buf: new Float32Array(len), muted: false, g: 1, peaks: new Float32Array(BINS), pdirty: false, merging: false };
    }

    /** Jede Aufnahme merkt sich Latenz und Ursprung ihres Starts – spätere Änderungen verschieben nichts. */
    newOp(k, t, x) {
      return { k, t, x0: x, x1: Infinity, nx: x, rtl: this.rtl, org: this.origin, tape: null, first: false, buf: null, layer: null, tail: null, fill: null };
    }

    startRec(t, x) {
      if (this.L > 0 && x < this.origin) x = this.origin;
      const op = this.newOp('rec', t, x);
      op.tape = new Tape();
      op.first = this.L === 0;
      t.state = 'rec';
      this.ops.push(op); this.open = op;
    }

    /** Overdub: legt eine neue, leere Schicht an und nimmt in sie hinein auf. */
    startDub(t, x) {
      if (x < this.origin) x = this.origin;
      this.flush(t);
      t.redo.length = 0;
      if (!this.ensureRoom(t.len)) { this.event('full', t.i); return; }
      const ly = this.newLayer(t.len);
      t.layers.push(ly);
      const op = this.newOp('dub', t, x);
      op.buf = ly.buf; op.layer = ly;
      t.state = 'dub';
      this.ops.push(op); this.open = op;
    }

    /** Beendet eine offene Aufnahme/Overdub an Zeitachsen-Position x. */
    close(op, x) {
      if (this.open === op) this.open = null;
      const t = op.t, XF = this.XF;
      if (op.k === 'dub') {
        op.x1 = Math.max(x, op.nx) + XF;
        t.state = 'play';
        return true;
      }
      if (op.first) {
        // Erster Loop: definiert die Grundlänge. Der Rest der Latenz-Verzögerung wird
        // nachträglich eingesammelt, dazu ein kurzer Nachlauf für die nahtlose Loop-Blende.
        const L = x - op.x0;
        if (L < this.minFirst) { this.cancel(op); this.event('short', t.i); return false; }
        this.L = L; this.origin = op.x0; this.playing = true;
        const ly = this.newLayer(L);
        t.layers = [ly]; t.redo = []; t.len = L; t.mult = 1; t.state = 'play'; t.g = 0;
        op.buf = ly.buf; op.layer = ly; op.tail = new Float32Array(XF); op.org = op.x0; op.x1 = op.x0 + L + XF;
        this.startFill(op, 0);
        return true;
      }
      // Weitere Spur: Länge rastet auf ein Vielfaches des ersten Loops ein.
      const d = x - op.x0;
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
      let start = mod(mod(this.f - this.origin, len) - off, len);
      if (start >= n1) start = 0;
      const j = { kind: 'fill', t: op.t, buf: b, op, tape, off, n1, len, start, done: 0 };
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
    }

    /** Ohne jeden Inhalt gibt es auch keine Grundlänge mehr. */
    maybeReset() {
      if (this.open || this.tracks.some((x) => x.layers.length)) return;
      this.L = 0; this.playing = false; this.ops.length = 0;
    }

    /** Schreibt verfügbare Eingangssamples einer Aufnahme in ihr Ziel. */
    runOp(op, fEnd) {
      const t = op.t;
      if (op.layer && t.layers.indexOf(op.layer) < 0) { this.drop(op); return; } // Schicht entfernt
      if (op.fill) return;                                                       // Einsetzen läuft noch
      const rtl = op.rtl, hist = this.hist, HM = this.HM;
      const avail = fEnd - rtl;
      const oldest = fEnd - this.H + 1024 - rtl;
      if (op.nx < oldest) {
        // Nur nach sehr langen Aussetzern: fehlende Daten als Stille behandeln
        if (op.tape) { while (op.nx < oldest) { op.tape.push(0); op.nx++; } }
        else op.nx = oldest;
      }
      const end = op.x1 < avail ? op.x1 : avail;
      let x = op.nx;
      if (x < end) {
        if (op.tape) {
          const maxEnd = op.x0 + this.maxLen;
          const lim = end < maxEnd ? end : maxEnd;
          const tape = op.tape;
          for (; x < lim; x++) tape.push(hist[(x + rtl) & HM]);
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
          for (; x < end; x++) this.add(op, x, hist[(x + rtl) & HM]);
        }
        op.nx = x;
      }
      if (op.nx >= op.x1) this.finish(op);
    }

    /** Mischt ein Sample additiv in die Schicht der Aufnahme (mit Ein-/Ausblende). */
    add(op, x, s) {
      const b = op.buf, len = b.length;
      const p = mod(x - op.org, len);
      let g = 1;
      const di = x - op.x0;
      if (di < this.XF) g = di / this.XF;
      if (op.x1 !== Infinity) { const de = op.x1 - x; if (de < this.XF) g *= de / this.XF; }
      const v = b[p] + s * g;
      b[p] = v;
      const ly = op.layer;
      const bin = (p * BINS / len) | 0;
      const av = v < 0 ? -v : v;
      if (av > ly.peaks[bin]) { ly.peaks[bin] = av; ly.pdirty = true; }
    }

    finish(op) {
      this.drop(op);
      const t = op.t, ly = op.layer;
      if (op.k === 'rec' && op.first && op.tail) {
        // Nahtlose Loop-Blende: Nachlauf (Fortsetzung des Endes) in den Anfang überblenden.
        const b = op.buf, tail = op.tail, XF = tail.length, n = Math.min(XF, b.length);
        for (let j = 0; j < n; j++) {
          const a = ((j + 0.5) / XF) * (Math.PI / 2);
          b[j] = b[j] * Math.sin(a) + tail[j] * Math.cos(a);
        }
      }
      if (ly && t.layers.indexOf(ly) >= 0) { if (op.first) this.queuePeaks(t, ly); else this.sendPeaks(t, ly); }
      this.emitState();
    }

    /** Beendet einen Overdub sofort – mit kurzer nachträglicher Ausblende statt hartem Schnitt. */
    cut(op) {
      if (op.k === 'dub' && op.nx > op.x0) {
        const XF = this.XF, b = op.buf, len = b.length, hist = this.hist, HM = this.HM;
        for (let x = Math.max(op.x0, op.nx - XF); x < op.nx; x++) {
          const di = x - op.x0, gin = di < XF ? di / XF : 1;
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
        if (o.tape) this.cancel(o); else this.cut(o);
      }
    }

    /** Letzte Schicht entfernen (sofort, mit kurzer Ausblende). Ohne Overdubs: Spur löschen. */
    undo(ti) {
      const t = this.tracks[ti];
      if (!t) return;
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
      t.state = 'play'; t.g = 0;
      for (const ly of t.layers) this.sendPeaks(t, ly);
    }

    /** Spur löschen – die Schichten blenden kurz aus statt hart abzubrechen. */
    clear(ti) {
      const t = this.tracks[ti];
      if (!t) return;
      this.flush(t);
      for (const o of this.ops.slice()) if (o.t === t) this.drop(o);
      if (t.layers.length) this.trash = { kind: 'track', ti, d: this.snap(t), L: this.L, playing: this.playing };
      for (const ly of t.layers) t.fading.push(ly);
      t.reset();
      this.maybeReset();
      this.emitState();
    }

    clearAll() {
      this.flush(null);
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
            if (a.muted || b.muted || a.merging || b.merging) continue;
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
        j.done += m; budget -= m;
      }
      if (j.done < n1) return false;
      const XF = this.XF, n = tape.n;
      if (op.first) {
        if (n > len) tape.copyTo(len, Math.min(n - len, op.tail.length), op.tail, 0); // Nachlauf für die Loop-Blende
      } else {
        for (let k = 0; k < XF && k < n1; k++) b[(j.off + k) % len] *= k / XF;      // Einblende
        for (let k = len; k < n; k++) b[(j.off + k) % len] += tape.get(k);           // zu spät getippt: Überhang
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
      let ig = this.ig, ipk = this.ipk, rpk = this.rpk, clips = this.clips;
      const igT = this.igT;
      if (inp) {
        for (let i = 0; i < n; i++) {
          ig += (igT - ig) * sm;
          const raw = inp[i];
          const ar = raw < 0 ? -raw : raw;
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
        for (let k = 0; k < ops.length; k++) this.runOp(ops[k], fEnd);
      }

      // 4) Wiedergabe: alle Schichten aller Spuren, synchron zum gemeinsamen Ursprung
      let mix = this.mix, tmp = this.tmp;
      if (mix.length < n) { mix = this.mix = new Float32Array(n); tmp = this.tmp = new Float32Array(n); }
      mix.fill(0, 0, n);
      const playing = this.playing, origin = this.origin;
      for (let ti = 0; ti < NT; ti++) {
        const t = this.tracks[ti];
        const active = t.layers.length > 0;
        if (!active && !t.fading.length) { t.g = 0; continue; }
        const target = playing && active && t.state !== 'rec' && !t.muted ? t.vol : 0;
        let g = t.g;
        if (g === 0 && target === 0) {
          for (const ly of t.layers) ly.g = ly.muted ? 0 : 1;
          t.fading.length = 0;
          continue;
        }
        tmp.fill(0, 0, n);
        for (const ly of t.layers) this.mixLayer(ly, ly.muted ? 0 : 1, tmp, f, n, origin);
        for (let k = 0; k < t.fading.length; k++) {
          const ly = t.fading[k];
          this.mixLayer(ly, 0, tmp, f, n, origin);
          if (ly.g === 0) { t.fading.splice(k, 1); k--; }
        }
        for (let i = 0; i < n; i++) { g += (target - g) * sm; mix[i] += tmp[i] * g; }
        t.g = Math.abs(g - target) < 1e-5 ? target : g;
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
        if (outR) outR[i] = y;
        const a = y < 0 ? -y : y;
        if (a > opk) opk = a;
      }
      this.opk = opk;

      // 8) Pegel und Wellenformen an die Oberfläche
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
      if (gl === 0 && target === 0) return;
      const b = ly.buf, len = b.length;
      let p = mod(f - origin, len);
      if (gl === target) {
        for (let i = 0; i < n; i++) { tmp[i] += b[p]; if (++p === len) p = 0; }
        return;
      }
      const sm = this.sm;
      for (let i = 0; i < n; i++) { gl += (target - gl) * sm; tmp[i] += b[p] * gl; if (++p === len) p = 0; }
      ly.g = Math.abs(gl - target) < 1e-5 ? target : gl;
    }

    // ───────────────────────── Latenz-Kalibrierung ─────────────────────────
    calibStart() {
      if (this.calib) return;
      const sr = this.sr, m = Math.round(0.008 * sr);
      const chirp = new Float32Array(m), f0 = 900, f1 = 6500, T = m / sr;
      for (let i = 0; i < m; i++) {
        const tt = i / sr;
        const ph = 2 * Math.PI * (f0 * tt + ((f1 - f0) * tt * tt) / (2 * T));
        const w = 0.5 - 0.5 * Math.cos((2 * Math.PI * i) / (m - 1));
        chirp[i] = Math.sin(ph) * w * 0.7;
      }
      const N = 5, gap = Math.round(0.62 * sr), start = this.f + Math.round(0.3 * sr);
      const emits = [];
      for (let k = 0; k < N; k++) emits.push(start + k * gap);
      this.calib = { chirp, emits, end: emits[N - 1] + gap };
    }

    runCalib(mix, f, n) {
      const c = this.calib, m = c.chirp.length, fe = f + n;
      for (let k = 0; k < c.emits.length; k++) {
        const e = c.emits[k];
        if (e >= fe || e + m <= f) continue;
        const a = Math.max(f, e), b = Math.min(fe, e + m);
        for (let x = a; x < b; x++) mix[x - f] += c.chirp[x - e];
      }
      if (fe >= c.end) {
        const s = c.emits[0], len = c.end - s, data = new Float32Array(len), HM = this.HM;
        for (let i = 0; i < len; i++) data[i] = this.hist[(s + i) & HM];
        this.calib = null;
        this.post({ type: 'calib', data, emits: c.emits.map((e) => e - s), chirp: c.chirp, sr: this.sr }, [data.buffer]);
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
        open: o ? { t: o.t.i, k: o.k, x0: o.x0, first: !!o.first, id: o.layer ? o.layer.id : 0 } : null,
        tracks: this.tracks.map((t) => ({
          s: t.state, len: t.len, mult: t.mult, muted: t.muted, vol: t.vol,
          layers: t.layers.map((l) => ({ id: l.id, muted: l.muted })),
          undo: Math.max(0, t.layers.length - 1), redo: t.redo.length,
        })),
      });
    }
  }

  // ───────────────────────── Hilfsfunktionen (Hauptthread) ─────────────────────────

  /** Findet die Roundtrip-Latenz (in Frames) per Kreuzkorrelation der Messsignale. */
  function analyzeCalib(data, emits, chirp, sr) {
    const m = chirp.length, maxLag = Math.round(0.55 * sr);
    const lags = [];
    for (const e of emits) {
      let best = 0, bestL = -1, sum = 0, cnt = 0;
      for (let l = 0; l < maxLag; l++) {
        const o = e + l;
        if (o + m > data.length) break;
        let acc = 0;
        for (let j = 0; j < m; j++) acc += chirp[j] * data[o + j];
        const a = acc < 0 ? -acc : acc;
        sum += a; cnt++;
        if (a > best) { best = a; bestL = l; }
      }
      if (cnt && bestL >= 0 && best > (sum / cnt) * 10 && best > 1e-4) lags.push(bestL);
    }
    if (lags.length < 3) return null;
    lags.sort((a, b) => a - b);
    const med = lags[lags.length >> 1];
    const near = lags.filter((l) => Math.abs(l - med) <= 0.002 * sr);
    if (near.length < 3) return null;
    return near.reduce((a, b) => a + b, 0) / near.length;
  }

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

  G.LoopCore = LoopCore;
  G.LoopTools = { Limiter, analyzeCalib, renderMix, encodeWav, BINS, NT };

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
