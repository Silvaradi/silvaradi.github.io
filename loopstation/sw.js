/*
 * Loopstation · Service Worker
 * Macht die App offline-fähig. Speichert ausschließlich die App-Dateien, niemals Aufnahmen.
 * Der Speicher ist nach Adresse (Scope) getrennt, damit mehrere Installationen derselben
 * Domain – etwa /loopstation/ und eine ältere unter / – sich nicht gegenseitig löschen.
 *
 * Aktualität: Die Seite selbst kommt online immer frisch aus dem Netz (höchstens 4 s warten),
 * nur ohne Netz aus dem Speicher. So ist eine neue Version beim nächsten Öffnen sofort da.
 * Seiten ab Version 1.0.eec095c melden sich bei einem Wechsel des Service Workers und bieten
 * dann selbst „Neu laden“ an. Ältere Seiten können das nicht: Sind sie gerade sichtbar, werden
 * sie nach der Übernahme einmal neu geladen.
 */
'use strict';
const VERSION = '1.0.80c1428';
const SCOPE = new URL(self.registration.scope).pathname;
const PREFIX = 'loopstation@' + SCOPE + '@';
const CACHE = PREFIX + VERSION;
const FILES = ['./', 'index.html', 'core.js', 'manifest.webmanifest', 'icon.svg', 'icon-192.png', 'icon-512.png', 'icon-maskable-512.png', 'apple-touch-icon.png'];

self.addEventListener('install', (e) => {
  // cache: 'reload' – am Browser-Zwischenspeicher vorbei, damit keine alte Datei unter der neuen Version landet
  e.waitUntil(caches.open(CACHE).then((c) => c.addAll(FILES.map((u) => new Request(u, { cache: 'reload' })))).then(() => self.skipWaiting()));
});

self.addEventListener('activate', (e) => {
  // Alte Versionen dieser Installation entfernen (bei Betrieb im Wurzelverzeichnis auch die alte Namensform)
  const stale = (k) => (k.startsWith(PREFIX) && k !== CACHE) || (SCOPE === '/' && k.startsWith('loopstation-'));
  e.waitUntil(
    caches.keys()
      .then((keys) => Promise.all(keys.filter(stale).map((k) => caches.delete(k))))
      .then(() => self.clients.claim())
      .then(() => self.clients.matchAll({ type: 'window' }))
      .then((list) => { const ids = list.map((c) => c.id); setTimeout(() => refreshOld(ids), 2500); })
  );
});

// Seiten, die sich gemeldet haben, entscheiden selbst über das Neuladen (nie mitten in einer Aufnahme)
const known = new Set();

/** Übernommene, sichtbare Seiten ohne Meldung sind ältere Fassungen: einmal neu laden. */
async function refreshOld(ids) {
  const list = await self.clients.matchAll({ type: 'window' });
  for (const c of list) {
    if (!ids.includes(c.id) || known.has(c.id) || c.visibilityState !== 'visible' || typeof c.navigate !== 'function') continue;
    c.navigate(c.url).catch(() => { /* nicht möglich: dann beim nächsten Öffnen */ });
  }
}

// Die geöffnete Seite fragt nach der Version, um gegebenenfalls „Neu laden“ anzubieten
self.addEventListener('message', (e) => {
  if (!e.source) return;
  if (e.source.id) known.add(e.source.id);
  if (e.data === 'version') e.source.postMessage({ type: 'version', version: VERSION });
});

const offline = () => new Response('Offline', { status: 503, headers: { 'Content-Type': 'text/plain; charset=utf-8' } });

/** Aus dem Netz (mit Prüfung auf Änderungen), aber höchstens ms Millisekunden warten. */
function fresh(req, ms) {
  const ctl = new AbortController();
  const timer = setTimeout(() => ctl.abort(), ms);
  return fetch(req, { cache: 'no-cache', signal: ctl.signal }).finally(() => clearTimeout(timer));
}

self.addEventListener('fetch', (e) => {
  const req = e.request;
  if (req.method !== 'GET') return;
  const url = new URL(req.url);
  if (url.origin !== self.location.origin || !url.pathname.startsWith(SCOPE)) return;
  if (req.mode === 'navigate') {
    e.respondWith((async () => {
      try {
        const res = await fresh(req, 4000);
        if (res.ok) return res;
      } catch (err) { /* offline oder zu langsam: gespeicherte Fassung */ }
      const c = await caches.open(CACHE);
      return (await c.match(req, { ignoreSearch: true })) || (await c.match('index.html')) || offline();
    })());
    return;
  }
  e.respondWith(caches.open(CACHE).then(async (c) => {
    const hit = await c.match(req, { ignoreSearch: true });
    if (hit) return hit;
    try {
      return await fetch(req);
    } catch (err) {
      return offline();
    }
  }));
});
