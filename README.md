# Loopstation

Mehrspur-Looper im Browser. Läuft komplett auf deinem Gerät: offline, ohne Konto, ohne Tracking.

**Starten:** https://silvaradi.github.io/loopstation/

- **Android:** Seite öffnen, „Als App installieren“ tippen.
- **iPhone:** In Safari öffnen, Teilen-Symbol, „Zum Home-Bildschirm“.

Datenschutz: Aufnahmen verlassen nie das Gerät. Die App baut keine Netzwerkverbindungen auf; das ist per Content-Security-Policy technisch gesperrt.

Aufbau: `loopstation/` enthält die App. `/` und `/loopify/` leiten dorthin weiter. Die `sw.js` im Wurzelverzeichnis entfernt eine ältere Installation unter `/`.
