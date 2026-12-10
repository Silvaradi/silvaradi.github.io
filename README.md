# TinyDAW

Mehrspur-Aufnahme im Browser: Spuren aufnehmen, übereinanderlegen und dazu spielen, einmal durch oder als Loop. Auch über einen eigenen Song oder Beat. Läuft komplett auf deinem Gerät: offline, ohne Konto, ohne Tracking.

**Starten:** https://silvaradi.github.io/loopstation/

- **Android:** Seite öffnen, „Als App installieren“ tippen.
- **iPhone:** In Safari öffnen, Teilen-Symbol, „Zum Home-Bildschirm“.

Bedienung in Kürze:

- **Aufnehmen, Abspielen, Pause, Stopp** (● ▶ ❚❚ ■) wie bei einem Aufnahmegerät: „Aufnehmen“ spielt dabei ab der Linie ab und nimmt eine neue Spur dazu auf; Pause behält die Stelle, Stopp geht an den Anfang. Ohne Loop beginnt jede Aufnahme sofort, mit Loop mit dem ersten Ton.
- **Loop** (Schalter oben): an = alles wiederholt sich endlos wie bei einer Loopstation, aus = es läuft einmal bis zum Ende.
- **Spuren** wie in einer DAW: oben das Zeitlineal, darunter jede Spur als Zeile, links ihr Kopf (Name, Lautsprecher an/aus, Lautstärke, EQ), rechts ihre Aufnahme als farbiger Clip mit Wellenform. Spur 1 oben, neue kommen unten dazu.
- **Spur entfernen:** lange auf eine Spur drücken (am Rechner: Rechtsklick oder Entf), dann das rote X; „Rückgängig“ in der Meldung holt sie zurück.
- **Linie:** zeigt die Position und geht durch Lineal und Spuren. Ins Lineal oder in eine Spur tippen springt dorthin; im Lineal (und angehalten an der Linie) lässt sie sich ziehen.
- **Audiodatei laden** (Knopf unten, MP3, WAV, M4A …): ohne Spuren wird sie zur ersten Spur und legt die Länge fest (höchstens 3 Minuten), sonst kommt sie als neue Spur dazu.

Datenschutz: Aufnahmen und geladene Audiodateien verlassen nie das Gerät; Dateien werden nur lokal gelesen. Die App baut keine Netzwerkverbindungen auf; das ist per Content-Security-Policy technisch gesperrt.

Aufbau: `loopstation/` enthält die App (die Adresse bleibt aus Kompatibilitätsgründen `/loopstation/`, damit Installationen und Links weiter funktionieren). `/` und `/loopify/` leiten dorthin weiter. Die `sw.js` im Wurzelverzeichnis entfernt eine ältere Installation unter `/`.
