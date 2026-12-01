/*
 * Loopstation · Service Worker
 * Macht die App offline-fähig. Speichert ausschließlich die App-Dateien, niemals Aufnahmen.
 * Der Speicher ist nach Adresse (Scope) getrennt, damit mehrere Installationen derselben
 * Domain – etwa /loopstation/ und eine ältere unter / – sich nicht gegenseitig löschen.
 */
'use strict';
const SCOPE = new URL(self.registration.scope).pathname;
const PREFIX = 'loopstation@' + SCOPE + '@';
const CACHE = PREFIX + '1.0.9ef5dfd';
const FILES = ['./', 'index.html', 'core.js', 'manifest.webmanifest', 'icon.svg', 'icon-192.png', 'icon-512.png', 'icon-maskable-512.png', 'apple-touch-icon.png'];

self.addEventListener('install', (e) => {
  e.waitUntil(caches.open(CACHE).then((c) => c.addAll(FILES)).then(() => self.skipWaiting()));
});

self.addEventListener('activate', (e) => {
  // Alte Versionen dieser Installation entfernen (bei Betrieb im Wurzelverzeichnis auch die alte Namensform)
  const stale = (k) => (k.startsWith(PREFIX) && k !== CACHE) || (SCOPE === '/' && k.startsWith('loopstation-'));
  e.waitUntil(
    caches.keys()
      .then((keys) => Promise.all(keys.filter(stale).map((k) => caches.delete(k))))
      .then(() => self.clients.claim())
  );
});

self.addEventListener('fetch', (e) => {
  const req = e.request;
  if (req.method !== 'GET') return;
  const url = new URL(req.url);
  if (url.origin !== self.location.origin || !url.pathname.startsWith(SCOPE)) return;
  e.respondWith(caches.open(CACHE).then(async (c) => {
    const hit = (await c.match(req, { ignoreSearch: true })) || (req.mode === 'navigate' ? await c.match('index.html') : undefined);
    if (hit) return hit;
    try {
      return await fetch(req);
    } catch (err) {
      return new Response('Offline', { status: 503, headers: { 'Content-Type': 'text/plain; charset=utf-8' } });
    }
  }));
});
