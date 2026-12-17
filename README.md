# PDF Multi Viewer

Lector de PDF **multipestaña, ultraliviano y de solo lectura** para celulares y tablets Android (Android 7.0+).

## Descarga

👉 **[Descargar PDF Multi Viewer v1.0.0 (APK)](https://github.com/EverTicona/PDF-Multi-Viewer/releases/download/v1.0.0/PDF-Multi-Viewer.apk)**

- Enlace directo: https://github.com/EverTicona/PDF-Multi-Viewer/releases/download/v1.0.0/PDF-Multi-Viewer.apk
- [Ver todas las versiones](https://github.com/EverTicona/PDF-Multi-Viewer/releases)

## Características

- **Múltiples PDFs a la vez:** pestañas superiores desplazables con ancho adaptable y selector rápido con buscador.
- **Posición de lectura exacta:** conserva la página y el desplazamiento exacto de cada pestaña al cambiar de documento o rotar la pantalla.
- **Consumo mínimo de RAM:** motor nativo `PdfRenderer`, caché ligera en `RGB_565` y liberación automática al cambiar de pestaña.
- **Zoom fluido:** pellizco (`1×` a `3×`) y doble toque (`1× ↔ 2×`).
- **Solo lectura:** sin opciones de edición ni descarga, compatible con *«Abrir con…»* y *«Compartir»* desde aplicaciones externas (incluyendo Microsoft SharePoint y OneDrive) y modo pantalla dividida.
- **Control de duplicados:** avisa si intentas abrir un archivo que ya está abierto.

## Compilación

```bash
./gradlew :app:assembleDebug
./gradlew :app:assembleRelease
```
