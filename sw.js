/*
 * Die Loopstation ist nach /loopstation/ umgezogen.
 * Dieser Service Worker ersetzt die alte Installation unter /, räumt ihren Offline-Speicher auf,
 * meldet sich ab und leitet offene Fenster zur neuen Adresse weiter.
 */
'use strict';
self.addEventListener('install', () => self.skipWaiting());
self.addEventListener('activate', (event) => {
  event.waitUntil((async () => {
    const keys = await caches.keys();
    await Promise.all(keys.filter((k) => k.startsWith('loopstation-') || k.startsWith('loopstation@/@')).map((k) => caches.delete(k)));
    await self.registration.unregister();
    const target = new URL('loopstation/', self.registration.scope).href;
    const wins = await self.clients.matchAll({ type: 'window' });
    await Promise.all(wins.map((c) => c.navigate(target).catch(() => null)));
  })());
});
