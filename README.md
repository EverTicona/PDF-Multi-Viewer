# PDF Multi Viewer

Lector de PDF **multipestaña, ultraliviano y de solo lectura** para teléfonos y tablets Android (Android 7.0 / API 24 en adelante), optimizado especialmente para dispositivos de RAM limitada como **Samsung Galaxy Tab A (Android 8–11, 2–3 GB de RAM)** y flujos de trabajo corporativos con **Microsoft SharePoint / OneDrive**.

---

## Descargar aplicación (APK final)

Puedes descargar el instalador firmado listo para instalar desde la sección **Releases** de este repositorio:

👉 **[Descargar última versión (`PDF-Multi-Viewer-v1.0.0.apk`)](https://github.com/EverTicona/PDF-Multi-Viewer/releases/latest)**

> Si el enlace directo no redirige desde tu visor de Markdown, abre la pestaña **Releases** en la barra lateral derecha de GitHub y descarga el archivo `.apk` de la versión más reciente.

### Instalación rápida en Android / Samsung Tab A
1. Descarga el archivo `PDF-Multi-Viewer-v1.0.0.apk` en la tablet o celular.
2. Tócalo desde *Mis Archivos* / *Descargas*.
3. Si Android lo solicita, habilita **Instalar apps desconocidas** para ese explorador y confirma **Instalar**.

---

## ¿Para qué sirve?

En entornos de trabajo con tablets donde se consulta documentación en **Microsoft SharePoint**, el visor web en navegador suele saturar la memoria y cerrarse con error, mientras que la app oficial de SharePoint solo permite ver un PDF a la vez.

**PDF Multi Viewer** resuelve ese problema permitiendo abrir y consultar **múltiples PDFs simultáneamente** en pestañas independientes, con **consumo mínimo de RAM**, **sin opciones de edición ni descarga** y conservando exactamente la página y posición donde el usuario dejó cada documento.

---

## Características principales

- **Motor nativo sin librerías pesadas:** usa únicamente `android.graphics.pdf.PdfRenderer` sobre `ParcelFileDescriptor`.
- **Múltiples pestañas adaptables:** barra superior con pestañas desplazables que reducen su ancho progresivamente conforme abres más documentos, más botón contador con **lista completa y buscador por nombre**.
- **Conservación exacta de posición por pestaña:** recuerda la página y el desplazamiento exacto en píxeles de cada PDF al cambiar de pestaña, rotar la pantalla o usar pantalla dividida.
- **Consumo mínimo de RAM:**
  - Solo la pestaña activa mantiene bitmaps en memoria (formato `RGB_565` y buffer reutilizable).
  - Pre-renderizado anticipado de páginas adyacentes para desplazamiento fluido.
  - Liberación automática al cambiar de pestaña y ante presión de memoria (`onTrimMemory` / modo baja RAM).
- **Zoom fluido (0 bytes extra de RAM):** pellizco (`1×` a `3×`) y doble toque (`1× ↔ 2×`) acelerados por GPU con desplazamiento continuo entre páginas.
- **Solo lectura y seguro:** no incluye botones de edición, descarga, guardado ni compartir. Los PDFs abiertos desde apps externas se respaldan únicamente en la caché privada de la app (inaccesible al usuario) y se eliminan automáticamente al cerrar cada pestaña.
- **Integración con Microsoft SharePoint / OneDrive:** aparece en **«Abrir en otra aplicación»** (`ACTION_VIEW`) y **«Compartir / Enviar copia»** (`ACTION_SEND` / `ACTION_SEND_MULTIPLE`), agregando cada PDF en una nueva pestaña sin cerrar los existentes (`singleTask`).
- **Control de duplicados:** detecta si intentas abrir un archivo que ya está abierto (por `Uri` o por nombre + tamaño exacto) y permite continuar donde estabas o abrir otra copia.
- **Reinicio limpio al actualizar:** si la app se actualiza o se limpia la caché del sistema, descarta referencias obsoletas silenciosamente sin mostrar errores al usuario.

---

## Cómo usarlo con Microsoft SharePoint

1. Abre la carpeta de trabajo en la app oficial de **Microsoft SharePoint** (o **OneDrive**).
2. Toca **`⋮`** en el PDF deseado → **Abrir en otra aplicación** (o **Compartir**) → **PDF Multi Viewer**.
3. Repite con otros PDFs: cada uno se abrirá en una nueva pestaña sin cerrar los anteriores.
4. *(Opcional)* También puedes pulsar **`+`** dentro de **PDF Multi Viewer** para seleccionar varios PDFs a la vez desde el dispositivo o OneDrive.

> **Nota para administradores de SharePoint:** configura la carpeta compartida en modo **Solo lectura** sin activar *"Bloquear descarga"*, ya que esa opción impide que la propia app de SharePoint envíe el archivo a cualquier visor externo.

---

## Requisitos técnicos

- **Android mínimo:** Android 7.0 (API 24)
- **Compatibilidad probada:** celulares y tablets (incluye pantalla dividida / `resizeableActivity="true"`)
- **Tamaño aproximado del APK Release:** ~2.9 MB

---

## Compilación y versionado (para desarrolladores)

1. Clona el repositorio y ábrelo en Android Studio.
2. Para compilar una versión **Debug**:
   ```bash
   ./gradlew :app:assembleDebug
   ```
3. Para compilar una versión **Release firmada**, crea un archivo `keystore.properties` en la raíz del proyecto (ignorado por Git):
   ```properties
   storeFile=keystore/pdf-multi-viewer-release.jks
   storePassword=TU_CONTRASEÑA
   keyAlias=pdfmultiviewer
   keyPassword=TU_CONTRASEÑA
   ```
   y ejecuta:
   ```bash
   ./gradlew :app:assembleRelease
   ```
4. Incrementa `versionCode` y `versionName` en `app/build.gradle.kts` antes de publicar cada nueva versión en **GitHub Releases**.
