package com.example.pdfmultiviwer

import android.Manifest
import android.annotation.SuppressLint
import android.app.ActivityManager
import android.content.ContentResolver
import android.content.Intent
import android.content.pm.PackageManager
import android.graphics.Bitmap
import android.graphics.Color
import android.graphics.Typeface
import android.graphics.pdf.PdfRenderer
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.os.ParcelFileDescriptor
import android.provider.OpenableColumns
import android.text.Editable
import android.text.TextUtils
import android.text.TextWatcher
import android.util.LruCache
import android.util.SparseIntArray
import android.util.TypedValue
import android.view.Gravity
import android.view.LayoutInflater
import android.view.View
import android.view.ViewGroup
import android.widget.EditText
import android.widget.ImageView
import android.widget.LinearLayout
import android.widget.TextView
import android.widget.Toast
import androidx.activity.enableEdgeToEdge
import androidx.activity.result.contract.ActivityResultContracts
import androidx.appcompat.app.AlertDialog
import androidx.appcompat.app.AppCompatActivity
import androidx.core.content.ContextCompat
import androidx.core.content.IntentCompat
import androidx.core.content.edit
import androidx.core.graphics.createBitmap
import androidx.core.util.isEmpty
import androidx.core.util.size
import androidx.core.view.ViewCompat
import androidx.core.view.WindowInsetsCompat
import androidx.recyclerview.widget.LinearLayoutManager
import androidx.recyclerview.widget.RecyclerView
import com.google.android.material.bottomsheet.BottomSheetDialog
import com.google.android.material.button.MaterialButton
import com.google.android.material.dialog.MaterialAlertDialogBuilder
import com.google.android.material.tabs.TabLayout
import org.json.JSONArray
import org.json.JSONObject
import java.io.File
import java.io.FileOutputStream
import java.io.IOException
import java.util.Collections
import java.util.IdentityHashMap
import java.util.concurrent.ExecutorService
import java.util.concurrent.Executors
import java.util.concurrent.atomic.AtomicInteger
import kotlin.math.roundToInt

class MainActivity : AppCompatActivity() {

    /**
     * Modelo ultraliviano por pestaña.
     * Las pestañas inactivas solo conservan estos metadatos en RAM (sin bitmaps ni PdfRenderer).
     */
    private data class PdfTab(
        val id: Long,
        val uri: Uri,
        val title: String,
        val fileSizeBytes: Long = -1L,
        @Volatile var privateCachePath: String? = null,
        var scrollPosition: Int = 0,
        var scrollOffset: Int = 0
    )

    private data class PdfMetadata(
        val title: String,
        val sizeBytes: Long
    )

    private data class PendingDuplicate(
        val uri: Uri,
        val metadata: PdfMetadata,
        val existingTabId: Long,
        val cacheExternally: Boolean
    )

    private enum class OpenErrorType {
        GENERIC,
        PASSWORD_PROTECTED,
        PERMISSION_DENIED
    }

    private lateinit var tabLayout: TabLayout
    private lateinit var btnTabList: View
    private lateinit var tvTabCount: TextView
    private lateinit var btnAddPdf: TextView
    private lateinit var zoomContainer: ZoomablePdfContainer
    private lateinit var recyclerPdfPages: RecyclerView
    private lateinit var emptyStateContainer: View
    private lateinit var btnOpenFirstPdf: MaterialButton
    private lateinit var tvPageIndicator: TextView
    private lateinit var layoutManager: LinearLayoutManager
    private lateinit var pageAdapter: PdfPageAdapter
    private var tabsListDialog: BottomSheetDialog? = null
    private var duplicateDialog: AlertDialog? = null

    private val openTabs = mutableListOf<PdfTab>()
    private var activeTabIndex: Int = -1
    private var isActiveDocumentLoaded: Boolean = false
    private var isUpdatingTabs: Boolean = false
    private var nextTabId: Long = 1L
    private var isLowRamMode: Boolean = false
    private var pendingFileUrisForPermission: List<Uri>? = null

    // Dimensiones calculadas dinámicamente desde resources.displayMetrics.widthPixels
    private var displayPageWidthPx: Int = 1
    private var renderPageWidthPx: Int = 1

    // Un solo hilo secuencial para PdfRenderer (no es thread-safe y solo permite 1 página abierta a la vez)
    private val pdfExecutor: ExecutorService = Executors.newSingleThreadExecutor()
    private val mainHandler = Handler(Looper.getMainLooper())
    private val renderGeneration = AtomicInteger(0)
    private val visibleRangeStart = AtomicInteger(-1)
    private val visibleRangeEnd = AtomicInteger(-1)

    // Recursos nativos exclusivos de la pestaña activa (accedidos únicamente desde pdfExecutor)
    private var activeDescriptor: ParcelFileDescriptor? = null
    private var activeRenderer: PdfRenderer? = null
    private var activeTempFile: File? = null
    // Buffer ARGB_8888 reutilizable en pdfExecutor para renderizar sin crear basura en GC y convertir a RGB_565 (mitad de RAM)
    private var scratchRenderBitmap: Bitmap? = null

    // Cola con prioridad: páginas visibles primero, pre-renderizado adyacente (+1, -1, +2) cuando el hilo está libre
    private val renderQueueLock = Any()
    private val visibleRenderQueue = LinkedHashSet<Int>()
    private val prefetchRenderQueue = LinkedHashSet<Int>()
    private var isRenderWorkerActive: Boolean = false

    // Gestión estricta de memoria en hilo principal: LruCache en RGB_565 (~2x más páginas en la misma RAM)
    private lateinit var bitmapCache: LruCache<Int, Bitmap>
    private val boundBitmaps = IdentityHashMap<ImageView, Bitmap>()
    private val pendingRecycleBitmaps: MutableSet<Bitmap> =
        Collections.newSetFromMap(IdentityHashMap())

    private val openDocumentLauncher =
        registerForActivityResult(ActivityResultContracts.StartActivityForResult()) { result ->
            if (result.resultCode == RESULT_OK) {
                val data = result.data ?: return@registerForActivityResult
                val uris = extractUrisFromIntent(data)
                if (uris.isNotEmpty()) {
                    openUris(uris, takePersistablePermission = true)
                }
            }
        }

    private val storagePermissionLauncher =
        registerForActivityResult(ActivityResultContracts.RequestPermission()) { granted ->
            val pending = pendingFileUrisForPermission
            pendingFileUrisForPermission = null
            if (granted && !pending.isNullOrEmpty()) {
                openUris(pending, takePersistablePermission = false)
            } else if (!granted) {
                Toast.makeText(
                    this,
                    getString(R.string.error_storage_permission_needed),
                    Toast.LENGTH_SHORT
                ).show()
            }
        }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        enableEdgeToEdge()
        setContentView(R.layout.activity_main)

        ViewCompat.setOnApplyWindowInsetsListener(findViewById(R.id.main)) { v, insets ->
            val systemBars = insets.getInsets(WindowInsetsCompat.Type.systemBars())
            v.setPadding(systemBars.left, systemBars.top, systemBars.right, systemBars.bottom)
            insets
        }

        detectLowRamMode()
        computePageDimensions()
        initBitmapCache()
        initViews()
        setupListeners()

        if (savedInstanceState != null) {
            restoreTabsState(savedInstanceState)
        } else {
            val hasIncomingPdf = isSupportedIncomingIntent(intent) &&
                extractUrisFromIntent(intent).isNotEmpty()
            restorePersistedSession(openActiveImmediately = !hasIncomingPdf)
            handleIncomingIntent(intent)
        }

        // Limpiar temporales huérfanos en segundo plano (preservando solo los de pestañas activas)
        val activeCachePaths = openTabs.mapNotNull { it.privateCachePath }.toSet()
        pdfExecutor.execute { cleanupStaleTempFilesOnWorker(activeCachePaths) }

        updateEmptyStateVisibility()
    }

    override fun onStart() {
        super.onStart()
        // Si los bitmaps se liberaron al pasar a segundo plano (onTrimMemory), re-renderizar visible de inmediato
        if (isActiveDocumentLoaded && openTabs.isNotEmpty()) {
            recyclerPdfPages.post {
                if (isDestroyed || !isActiveDocumentLoaded) return@post
                updateVisibleRange()
                ensureVisiblePagesRendered()
                scheduleAdjacentPrefetch(renderGeneration.get())
            }
        }
    }

    override fun onNewIntent(intent: Intent) {
        super.onNewIntent(intent)
        setIntent(intent)
        // Guardar posición de la pestaña actual antes de abrir un PDF externo como nueva pestaña
        saveCurrentTabPosition()
        handleIncomingIntent(intent)
    }

    override fun onPause() {
        saveCurrentTabPosition()
        persistTabsSession()
        super.onPause()
    }

    override fun onTrimMemory(level: Int) {
        super.onTrimMemory(level)
        if (level >= TRIM_MEMORY_UI_HIDDEN) {
            // App oculta en segundo plano (Samsung One UI / multitarea): liberar toda la RAM de bitmaps
            clearRenderQueues()
            clearAllBitmapsImmediate()
            pdfExecutor.execute { recycleScratchBitmapOnWorker() }
        } else if (level >= TRIM_MEMORY_RUNNING_LOW_VALUE) {
            // Presión de RAM en primer plano (tablets de 2 GB): vaciar páginas en caché fuera de pantalla
            if (::bitmapCache.isInitialized) {
                bitmapCache.evictAll()
            }
            pdfExecutor.execute { recycleScratchBitmapOnWorker() }
        }
    }

    override fun onLowMemory() {
        super.onLowMemory()
        if (::bitmapCache.isInitialized) {
            bitmapCache.evictAll()
        }
        pdfExecutor.execute { recycleScratchBitmapOnWorker() }
    }

    override fun onSaveInstanceState(outState: Bundle) {
        saveCurrentTabPosition()
        super.onSaveInstanceState(outState)
        outState.putStringArrayList(STATE_URIS, ArrayList(openTabs.map { it.uri.toString() }))
        outState.putStringArrayList(STATE_TITLES, ArrayList(openTabs.map { it.title }))
        outState.putLongArray(STATE_SIZES, openTabs.map { it.fileSizeBytes }.toLongArray())
        outState.putStringArrayList(
            STATE_CACHE_PATHS,
            ArrayList(openTabs.map { it.privateCachePath.orEmpty() })
        )
        outState.putIntArray(STATE_POSITIONS, openTabs.map { it.scrollPosition }.toIntArray())
        outState.putIntArray(STATE_OFFSETS, openTabs.map { it.scrollOffset }.toIntArray())
        outState.putInt(STATE_ACTIVE_INDEX, activeTabIndex)
    }

    override fun onDestroy() {
        tabsListDialog?.dismiss()
        tabsListDialog = null
        duplicateDialog?.dismiss()
        duplicateDialog = null
        renderGeneration.incrementAndGet()
        clearRenderQueues()
        mainHandler.removeCallbacksAndMessages(null)
        clearAllBitmapsImmediate()
        pdfExecutor.execute {
            closeNativeDocumentOnWorker()
        }
        pdfExecutor.shutdown()
        super.onDestroy()
    }

    private fun detectLowRamMode() {
        val am = getSystemService(ACTIVITY_SERVICE) as? ActivityManager
        val maxHeapMb = Runtime.getRuntime().maxMemory() / (1024L * 1024L)
        isLowRamMode = (am?.isLowRamDevice == true) || maxHeapMb <= LOW_RAM_HEAP_THRESHOLD_MB
    }

    private fun computePageDimensions() {
        val screenWidthPx = resources.displayMetrics.widthPixels
        val horizontalPaddingPx = dpToPx(16)
        displayPageWidthPx = (screenWidthPx - horizontalPaddingPx).coerceAtLeast(1)
        val maxRenderWidth = if (isLowRamMode) MAX_RENDER_WIDTH_LOW_RAM_PX else MAX_RENDER_WIDTH_PX
        renderPageWidthPx = displayPageWidthPx.coerceAtMost(maxRenderWidth)
    }

    private fun initBitmapCache() {
        val maxMemoryKb = (Runtime.getRuntime().maxMemory() / 1024L).toInt()
        val cacheSizeKb = if (isLowRamMode) {
            (maxMemoryKb / 10).coerceIn(MIN_CACHE_LOW_RAM_KB, MAX_CACHE_LOW_RAM_KB)
        } else {
            (maxMemoryKb / 8).coerceIn(MIN_CACHE_KB, MAX_CACHE_KB)
        }
        bitmapCache = object : LruCache<Int, Bitmap>(cacheSizeKb) {
            override fun sizeOf(key: Int, value: Bitmap): Int {
                return (value.allocationByteCount / 1024).coerceAtLeast(1)
            }

            override fun entryRemoved(
                evicted: Boolean,
                key: Int,
                oldValue: Bitmap,
                newValue: Bitmap?
            ) {
                if (oldValue !== newValue) {
                    recycleBitmapIfUnused(oldValue)
                }
            }
        }
    }

    private fun initViews() {
        tabLayout = findViewById(R.id.tabLayout)
        btnTabList = findViewById(R.id.btnTabList)
        tvTabCount = findViewById(R.id.tvTabCount)
        btnAddPdf = findViewById(R.id.btnAddPdf)
        zoomContainer = findViewById(R.id.zoomContainer)
        recyclerPdfPages = findViewById(R.id.recyclerPdfPages)
        emptyStateContainer = findViewById(R.id.emptyStateContainer)
        btnOpenFirstPdf = findViewById(R.id.btnOpenFirstPdf)
        tvPageIndicator = findViewById(R.id.tvPageIndicator)

        layoutManager = LinearLayoutManager(this, LinearLayoutManager.VERTICAL, false).apply {
            // Desactivar prefetch desconectado evita ViewHolders enlazados fuera de ventana sin refrescar
            isItemPrefetchEnabled = false
        }
        pageAdapter = PdfPageAdapter()

        recyclerPdfPages.layoutManager = layoutManager
        recyclerPdfPages.adapter = pageAdapter
        // Sin caché extra de ViewHolders fuera de pantalla para liberar y reciclar bitmaps inmediatamente al hacer scroll
        recyclerPdfPages.setItemViewCacheSize(0)
        recyclerPdfPages.itemAnimator = null
    }

    private fun setupListeners() {
        val openClick = View.OnClickListener { launchDocumentPicker() }
        btnAddPdf.setOnClickListener(openClick)
        btnOpenFirstPdf.setOnClickListener(openClick)
        btnTabList.setOnClickListener { showTabsListDialog() }

        tabLayout.addOnLayoutChangeListener { _, left, _, right, _, oldLeft, _, oldRight, _ ->
            if ((right - left) != (oldRight - oldLeft) && openTabs.isNotEmpty()) {
                tabLayout.post { updateAllTabWidths() }
            }
        }

        tabLayout.addOnTabSelectedListener(object : TabLayout.OnTabSelectedListener {
            override fun onTabSelected(tab: TabLayout.Tab) {
                if (!isUpdatingTabs && tab.position != activeTabIndex) {
                    switchToTab(tab.position, updateTabSelection = false)
                }
            }

            override fun onTabUnselected(tab: TabLayout.Tab) = Unit
            override fun onTabReselected(tab: TabLayout.Tab) = Unit
        })

        recyclerPdfPages.addOnScrollListener(object : RecyclerView.OnScrollListener() {
            override fun onScrolled(recyclerView: RecyclerView, dx: Int, dy: Int) {
                updateVisibleRange()
                updatePageIndicator()
            }

            override fun onScrollStateChanged(recyclerView: RecyclerView, newState: Int) {
                if (newState == RecyclerView.SCROLL_STATE_IDLE) {
                    updateVisibleRange()
                    ensureVisiblePagesRendered()
                    scheduleAdjacentPrefetch(renderGeneration.get())
                    saveCurrentTabPosition()
                }
            }
        })
    }

    private fun launchDocumentPicker() {
        val intent = Intent(Intent.ACTION_OPEN_DOCUMENT).apply {
            addCategory(Intent.CATEGORY_OPENABLE)
            type = "application/pdf"
            putExtra(Intent.EXTRA_ALLOW_MULTIPLE, true)
            addFlags(
                Intent.FLAG_GRANT_READ_URI_PERMISSION or
                    Intent.FLAG_GRANT_PERSISTABLE_URI_PERMISSION
            )
        }
        openDocumentLauncher.launch(intent)
    }

    private fun isSupportedIncomingIntent(intent: Intent?): Boolean {
        val action = intent?.action ?: return false
        return action == Intent.ACTION_VIEW ||
            action == Intent.ACTION_SEND ||
            action == Intent.ACTION_SEND_MULTIPLE
    }

    private fun handleIncomingIntent(intent: Intent?) {
        if (intent == null || !isSupportedIncomingIntent(intent)) return
        val uris = extractUrisFromIntent(intent)
        if (uris.isNotEmpty()) {
            // Los PDFs provenientes de SharePoint/OneDrive/Teams/correo tienen permisos temporales:
            // se respaldan en caché privada de la app (inaccesible al usuario) y se borran al cerrar la pestaña.
            openUris(uris, takePersistablePermission = false, cacheExternally = true)
        }
    }

    private fun extractUrisFromIntent(intent: Intent): List<Uri> {
        val result = LinkedHashSet<Uri>()
        when (intent.action) {
            Intent.ACTION_SEND -> {
                IntentCompat.getParcelableExtra(intent, Intent.EXTRA_STREAM, Uri::class.java)
                    ?.let { result.add(it) }
            }
            Intent.ACTION_SEND_MULTIPLE -> {
                IntentCompat.getParcelableArrayListExtra(
                    intent,
                    Intent.EXTRA_STREAM,
                    Uri::class.java
                )?.let { result.addAll(it) }
            }
        }
        val clipData = intent.clipData
        if (clipData != null && clipData.itemCount > 0) {
            for (i in 0 until clipData.itemCount) {
                clipData.getItemAt(i)?.uri?.let { result.add(it) }
            }
        }
        intent.data?.let { result.add(it) }
        return result.toList()
    }

    private fun openUris(
        uris: List<Uri>,
        takePersistablePermission: Boolean,
        cacheExternally: Boolean = false
    ) {
        // En Android ≤ 12, si alguna URI usa esquema file://, verificar permiso READ_EXTERNAL_STORAGE
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.TIRAMISU &&
            uris.any { it.scheme == ContentResolver.SCHEME_FILE } &&
            ContextCompat.checkSelfPermission(
                this,
                Manifest.permission.READ_EXTERNAL_STORAGE
            ) != PackageManager.PERMISSION_GRANTED
        ) {
            pendingFileUrisForPermission = uris
            storagePermissionLauncher.launch(Manifest.permission.READ_EXTERNAL_STORAGE)
            return
        }

        // Guardar posición exacta de la pestaña activa antes de abrir nuevas pestañas
        saveCurrentTabPosition()

        var targetIndex = -1
        val pendingDuplicates = ArrayDeque<PendingDuplicate>()

        isUpdatingTabs = true
        try {
            for (uri in uris) {
                if (takePersistablePermission) {
                    try {
                        contentResolver.takePersistableUriPermission(
                            uri,
                            Intent.FLAG_GRANT_READ_URI_PERMISSION
                        )
                    } catch (_: SecurityException) {
                        // Algunos proveedores solo otorgan permiso temporal; se continúa normalmente
                    }
                }

                val metadata = resolvePdfMetadata(uri)
                val existingIndex = findExistingTabIndex(uri, metadata.title, metadata.sizeBytes)
                if (existingIndex >= 0) {
                    pendingDuplicates.addLast(
                        PendingDuplicate(
                            uri = uri,
                            metadata = metadata,
                            existingTabId = openTabs[existingIndex].id,
                            cacheExternally = cacheExternally
                        )
                    )
                } else {
                    val newTab = PdfTab(
                        id = nextTabId++,
                        uri = uri,
                        title = metadata.title,
                        fileSizeBytes = metadata.sizeBytes
                    )
                    openTabs.add(newTab)
                    addTabToLayout(newTab)
                    targetIndex = openTabs.lastIndex
                    if (cacheExternally && uri.scheme == ContentResolver.SCHEME_CONTENT) {
                        scheduleExternalCacheCopy(newTab)
                    }
                }
            }
        } finally {
            isUpdatingTabs = false
        }

        if (targetIndex in openTabs.indices) {
            if (targetIndex != activeTabIndex) {
                switchToTab(targetIndex, updateTabSelection = true)
            } else if (!isActiveDocumentLoaded) {
                openActiveDocument()
            }
        }
        updateEmptyStateVisibility()
        persistTabsSession()

        if (pendingDuplicates.isNotEmpty()) {
            showNextDuplicateDialog(pendingDuplicates)
        }
    }

    private fun scheduleExternalCacheCopy(tab: PdfTab) {
        pdfExecutor.execute {
            if (tab.privateCachePath != null) return@execute
            val copied = copyUriToPrivateDirOnWorker(tab.uri, EXTERNAL_TABS_CACHE_DIR, "ext_${tab.id}_${System.currentTimeMillis()}.pdf")
            if (copied != null) {
                tab.privateCachePath = copied.absolutePath
                mainHandler.post {
                    if (!isDestroyed) {
                        persistTabsSession()
                    }
                }
            }
        }
    }

    private fun findExistingTabIndex(uri: Uri, title: String, sizeBytes: Long): Int {
        return openTabs.indexOfFirst { tab ->
            tab.uri == uri || (
                sizeBytes > 0L &&
                    tab.fileSizeBytes > 0L &&
                    tab.fileSizeBytes == sizeBytes &&
                    tab.title.equals(title, ignoreCase = true)
                )
        }
    }

    private fun showNextDuplicateDialog(queue: ArrayDeque<PendingDuplicate>) {
        if (isFinishing || isDestroyed || queue.isEmpty()) return
        val duplicate = queue.removeFirst()

        val existingIndex = openTabs.indexOfFirst { it.id == duplicate.existingTabId }
        if (existingIndex == -1) {
            openTabAsNewCopy(duplicate.uri, duplicate.metadata, duplicate.cacheExternally)
            showNextDuplicateDialog(queue)
            return
        }

        saveCurrentTabPosition()
        val existingTab = openTabs[existingIndex]
        val currentPage = existingTab.scrollPosition + 1

        duplicateDialog?.dismiss()
        val dialog = MaterialAlertDialogBuilder(this)
            .setTitle(R.string.duplicate_pdf_title)
            .setMessage(getString(R.string.duplicate_pdf_message, existingTab.title, currentPage))
            .setPositiveButton(R.string.duplicate_pdf_continue) { _, _ ->
                val idx = openTabs.indexOfFirst { it.id == duplicate.existingTabId }
                if (idx in openTabs.indices && idx != activeTabIndex) {
                    switchToTab(idx, updateTabSelection = true)
                }
                showNextDuplicateDialog(queue)
            }
            .setNeutralButton(R.string.duplicate_pdf_open_another) { _, _ ->
                openTabAsNewCopy(duplicate.uri, duplicate.metadata, duplicate.cacheExternally)
                showNextDuplicateDialog(queue)
            }
            .setNegativeButton(R.string.cancel) { _, _ ->
                showNextDuplicateDialog(queue)
            }
            .setOnCancelListener {
                showNextDuplicateDialog(queue)
            }
            .create()

        dialog.setOnDismissListener {
            if (duplicateDialog === dialog) {
                duplicateDialog = null
            }
        }
        duplicateDialog = dialog
        dialog.show()
    }

    private fun openTabAsNewCopy(uri: Uri, metadata: PdfMetadata, cacheExternally: Boolean) {
        saveCurrentTabPosition()
        isUpdatingTabs = true
        val newIndex: Int
        val newTab: PdfTab
        try {
            newTab = PdfTab(
                id = nextTabId++,
                uri = uri,
                title = metadata.title,
                fileSizeBytes = metadata.sizeBytes
            )
            openTabs.add(newTab)
            addTabToLayout(newTab)
            newIndex = openTabs.lastIndex
        } finally {
            isUpdatingTabs = false
        }
        if (cacheExternally && uri.scheme == ContentResolver.SCHEME_CONTENT) {
            scheduleExternalCacheCopy(newTab)
        }
        switchToTab(newIndex, updateTabSelection = true)
        updateEmptyStateVisibility()
        persistTabsSession()
    }

    private fun addTabToLayout(pdfTab: PdfTab) {
        val tab = tabLayout.newTab()
        tab.customView = createTabCustomView(pdfTab)
        tabLayout.addTab(tab, false)
    }

    private fun createTabCustomView(pdfTab: PdfTab): View {
        val textColor = resolveThemeColor(com.google.android.material.R.attr.colorOnSurface)

        val container = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(dpToPx(8), 0, dpToPx(2), 0)
        }

        val titleView = TextView(this).apply {
            text = pdfTab.title
            maxLines = 1
            ellipsize = TextUtils.TruncateAt.END
            maxWidth = dpToPx(MAX_TAB_TITLE_WIDTH_DP)
            setTextSize(TypedValue.COMPLEX_UNIT_SP, 13f)
            setTextColor(textColor)
        }

        val closeView = TextView(this).apply {
            text = getString(R.string.close_tab_symbol)
            contentDescription = getString(R.string.close_tab)
            gravity = Gravity.CENTER
            setTextSize(TypedValue.COMPLEX_UNIT_SP, 11f)
            setTextColor(textColor)
            alpha = 0.75f
            isClickable = true
            isFocusable = true
            val bgAttr = TypedValue()
            if (theme.resolveAttribute(
                    android.R.attr.selectableItemBackgroundBorderless,
                    bgAttr,
                    true
                )
            ) {
                setBackgroundResource(bgAttr.resourceId)
            }
            setOnClickListener {
                closeTabById(pdfTab.id)
            }
        }

        val titleParams = LinearLayout.LayoutParams(
            LinearLayout.LayoutParams.WRAP_CONTENT,
            LinearLayout.LayoutParams.WRAP_CONTENT
        ).apply {
            marginEnd = dpToPx(2)
        }
        val closeParams = LinearLayout.LayoutParams(dpToPx(30), dpToPx(28))

        container.addView(titleView, titleParams)
        container.addView(closeView, closeParams)
        return container
    }

    /**
     * Ajusta progresivamente el ancho de todas las pestañas según cuántos PDFs estén abiertos:
     * anchas con 1–2 documentos y cada vez más compactas conforme se abren más (hasta un mínimo legible).
     */
    private fun updateAllTabWidths() {
        val tabCount = tabLayout.tabCount
        if (tabCount == 0) return

        val barWidth = tabLayout.width.takeIf { it > 0 }
            ?: (resources.displayMetrics.widthPixels - dpToPx(72)).coerceAtLeast(dpToPx(160))
        val chromePerTabPx = dpToPx(38)
        val targetTitleWidthPx = ((barWidth / tabCount) - chromePerTabPx)
            .coerceIn(dpToPx(MIN_TAB_TITLE_WIDTH_DP), dpToPx(MAX_TAB_TITLE_WIDTH_DP))

        val isCompact = targetTitleWidthPx < dpToPx(110)
        val textSizeSp = if (isCompact) 12f else 13f
        val padStartPx = if (isCompact) dpToPx(5) else dpToPx(8)
        val closeWidthPx = if (isCompact) dpToPx(26) else dpToPx(30)

        for (i in 0 until tabCount) {
            val customView = tabLayout.getTabAt(i)?.customView as? LinearLayout ?: continue
            val pdfTab = openTabs.getOrNull(i) ?: continue
            val titleView = customView.getChildAt(0) as? TextView ?: continue
            val closeView = customView.getChildAt(1) as? TextView

            customView.setPadding(padStartPx, 0, dpToPx(2), 0)

            val displayTitle = if (
                isCompact &&
                pdfTab.title.endsWith(".pdf", ignoreCase = true) &&
                pdfTab.title.length > 4
            ) {
                pdfTab.title.dropLast(4)
            } else {
                pdfTab.title
            }
            if (titleView.text.toString() != displayTitle) {
                titleView.text = displayTitle
            }
            if (titleView.maxWidth != targetTitleWidthPx) {
                titleView.maxWidth = targetTitleWidthPx
            }
            titleView.setTextSize(TypedValue.COMPLEX_UNIT_SP, textSizeSp)

            if (closeView != null && closeView.layoutParams.width != closeWidthPx) {
                closeView.layoutParams = closeView.layoutParams.apply { width = closeWidthPx }
            }
        }
    }

    private fun closeAllTabs() {
        if (openTabs.isEmpty()) return
        val cachePathsToDelete = openTabs.mapNotNull { it.privateCachePath }
        releaseActiveDocument()
        openTabs.clear()
        activeTabIndex = -1
        isUpdatingTabs = true
        try {
            tabLayout.removeAllTabs()
        } finally {
            isUpdatingTabs = false
        }
        pdfExecutor.execute {
            for (path in cachePathsToDelete) {
                try {
                    File(path).delete()
                } catch (_: Exception) {
                }
            }
            cleanupStaleTempFilesOnWorker(emptySet())
        }
        updateEmptyStateVisibility()
        persistTabsSession()
    }

    private fun showTabsListDialog() {
        if (openTabs.isEmpty()) return
        // Actualizar página actual de la pestaña activa antes de mostrar la lista
        saveCurrentTabPosition()

        tabsListDialog?.dismiss()
        val dialog = BottomSheetDialog(this)
        val sheetView = LayoutInflater.from(this).inflate(R.layout.dialog_tabs_list, null)
        dialog.setContentView(sheetView)

        val tvSheetTitle: TextView = sheetView.findViewById(R.id.tvSheetTitle)
        val btnCloseAllTabs: TextView = sheetView.findViewById(R.id.btnCloseAllTabs)
        val etSearchTabs: EditText = sheetView.findViewById(R.id.etSearchTabs)
        val recyclerTabsList: RecyclerView = sheetView.findViewById(R.id.recyclerTabsList)
        val tvNoSearchResults: TextView = sheetView.findViewById(R.id.tvNoSearchResults)

        var currentQuery = ""
        lateinit var listAdapter: TabsListAdapter

        fun refreshSheetList() {
            if (openTabs.isEmpty()) {
                dialog.dismiss()
                return
            }
            tvSheetTitle.text = getString(R.string.tabs_sheet_title, openTabs.size)
            val filtered = if (currentQuery.isBlank()) {
                openTabs.toList()
            } else {
                openTabs.filter { it.title.contains(currentQuery, ignoreCase = true) }
            }
            val activeId = openTabs.getOrNull(activeTabIndex)?.id ?: -1L
            listAdapter.submit(filtered, activeId)
            val hasResults = filtered.isNotEmpty()
            recyclerTabsList.visibility = if (hasResults) View.VISIBLE else View.GONE
            tvNoSearchResults.visibility = if (hasResults) View.GONE else View.VISIBLE
        }

        listAdapter = TabsListAdapter(
            onSelectTab = { selectedTab ->
                val targetIdx = openTabs.indexOfFirst { it.id == selectedTab.id }
                if (targetIdx in openTabs.indices && targetIdx != activeTabIndex) {
                    switchToTab(targetIdx, updateTabSelection = true)
                }
                dialog.dismiss()
            },
            onCloseTab = { tabToClose ->
                closeTabById(tabToClose.id)
                refreshSheetList()
            }
        )

        recyclerTabsList.layoutManager = LinearLayoutManager(this)
        recyclerTabsList.adapter = listAdapter

        btnCloseAllTabs.setOnClickListener {
            closeAllTabs()
            dialog.dismiss()
        }

        etSearchTabs.addTextChangedListener(object : TextWatcher {
            override fun beforeTextChanged(s: CharSequence?, start: Int, count: Int, after: Int) = Unit
            override fun onTextChanged(s: CharSequence?, start: Int, before: Int, count: Int) = Unit
            override fun afterTextChanged(s: Editable?) {
                currentQuery = s?.toString()?.trim().orEmpty()
                refreshSheetList()
            }
        })

        dialog.setOnDismissListener {
            if (tabsListDialog === dialog) {
                tabsListDialog = null
            }
        }

        refreshSheetList()
        tabsListDialog = dialog
        dialog.show()
    }

    /**
     * Guarda obligatoriamente la posición exacta (índice de página + offset en píxeles)
     * de la pestaña actualmente visible.
     */
    private fun saveCurrentTabPosition() {
        if (!isActiveDocumentLoaded || activeTabIndex !in openTabs.indices) return
        val pos = layoutManager.findFirstVisibleItemPosition()
        if (pos == RecyclerView.NO_POSITION) return
        val offset = layoutManager.findViewByPosition(pos)?.top ?: 0
        val currentTab = openTabs[activeTabIndex]
        currentTab.scrollPosition = pos
        currentTab.scrollOffset = offset
    }

    private fun switchToTab(targetIndex: Int, updateTabSelection: Boolean) {
        if (targetIndex !in openTabs.indices) return

        // 1. Guardar posición exacta de la pestaña que se abandona ANTES de liberar recursos
        saveCurrentTabPosition()

        // 2. Liberar inmediatamente todos los bitmaps y cerrar PdfRenderer de la pestaña anterior
        releaseActiveDocument()

        // 3. Activar nueva pestaña
        activeTabIndex = targetIndex
        if (updateTabSelection) {
            isUpdatingTabs = true
            try {
                tabLayout.getTabAt(activeTabIndex)?.select()
            } finally {
                isUpdatingTabs = false
            }
        }

        // 4. Abrir el nuevo PDF bajo demanda y restaurar su posición exacta
        openActiveDocument()
    }

    private fun closeTabById(tabId: Long) {
        val indexToRemove = openTabs.indexOfFirst { it.id == tabId }
        if (indexToRemove == -1) return

        // Guardar posición actual antes de modificar pestañas
        saveCurrentTabPosition()

        val closingActive = (indexToRemove == activeTabIndex)
        if (closingActive) {
            releaseActiveDocument()
        }

        val removedTab = openTabs.removeAt(indexToRemove)
        removedTab.privateCachePath?.let { path ->
            pdfExecutor.execute {
                try {
                    File(path).delete()
                } catch (_: Exception) {
                }
            }
        }

        isUpdatingTabs = true
        try {
            tabLayout.removeTabAt(indexToRemove)
            when {
                openTabs.isEmpty() -> {
                    activeTabIndex = -1
                }
                closingActive -> {
                    activeTabIndex = indexToRemove.coerceAtMost(openTabs.lastIndex)
                    tabLayout.getTabAt(activeTabIndex)?.select()
                }
                indexToRemove < activeTabIndex -> {
                    activeTabIndex -= 1
                    tabLayout.getTabAt(activeTabIndex)?.select()
                }
            }
        } finally {
            isUpdatingTabs = false
        }

        if (closingActive && activeTabIndex in openTabs.indices) {
            openActiveDocument()
        }
        updateEmptyStateVisibility()
        persistTabsSession()
    }

    private fun releaseActiveDocument() {
        isActiveDocumentLoaded = false
        renderGeneration.incrementAndGet()
        visibleRangeStart.set(-1)
        visibleRangeEnd.set(-1)
        clearRenderQueues()
        clearAllBitmapsImmediate()
        zoomContainer.resetZoom()
        pageAdapter.clear()
        tvPageIndicator.visibility = View.GONE
        pdfExecutor.execute {
            closeNativeDocumentOnWorker()
        }
    }

    private fun openActiveDocument() {
        val tab = openTabs.getOrNull(activeTabIndex) ?: return
        val generation = renderGeneration.incrementAndGet()
        isActiveDocumentLoaded = false
        visibleRangeStart.set(-1)
        visibleRangeEnd.set(-1)
        clearRenderQueues()
        clearAllBitmapsImmediate()
        zoomContainer.resetZoom()
        updateEmptyStateVisibility()

        val targetPageToMeasure = tab.scrollPosition.coerceAtLeast(0)
        val displayWidth = displayPageWidthPx

        pdfExecutor.execute {
            closeNativeDocumentOnWorker()
            if (renderGeneration.get() != generation) return@execute

            var pfd: ParcelFileDescriptor? = null
            var renderer: PdfRenderer? = null
            var tempFile: File? = null
            var errorType = OpenErrorType.GENERIC

            try {
                // Si la pestaña externa (SharePoint/OneDrive/correo) ya tiene copia privada en cacheDir, abrirla directo
                val cachedLocalFile = tab.privateCachePath
                    ?.let { File(it) }
                    ?.takeIf { it.exists() && it.length() > 0L }

                if (cachedLocalFile != null) {
                    pfd = ParcelFileDescriptor.open(cachedLocalFile, ParcelFileDescriptor.MODE_READ_ONLY)
                } else {
                    try {
                        pfd = openPdfDescriptor(tab.uri)
                    } catch (_: SecurityException) {
                        errorType = OpenErrorType.PERMISSION_DENIED
                        throw SecurityException("Sin permiso de lectura")
                    }
                }

                if (pfd != null) {
                    try {
                        renderer = PdfRenderer(pfd)
                    } catch (_: SecurityException) {
                        errorType = OpenErrorType.PASSWORD_PROTECTED
                        throw SecurityException("PDF protegido con contraseña")
                    } catch (_: IOException) {
                        // Algunos proveedores (Gmail, Drive, WhatsApp) devuelven un stream no-seekable:
                        // cerrar el descriptor original y copiar a un archivo temporal liviano en cacheDir.
                        try {
                            pfd.close()
                        } catch (_: Exception) {
                        }
                        pfd = null
                    }
                }

                if (renderer == null) {
                    tempFile = copyUriToTempFileOnWorker(tab.uri)
                        ?: throw IOException("No se pudo leer el flujo del PDF")
                    pfd = ParcelFileDescriptor.open(tempFile, ParcelFileDescriptor.MODE_READ_ONLY)
                    try {
                        renderer = PdfRenderer(pfd)
                    } catch (_: SecurityException) {
                        errorType = OpenErrorType.PASSWORD_PROTECTED
                        throw SecurityException("PDF protegido con contraseña")
                    }
                }

                val activePdfRenderer = renderer
                val pageCount = activePdfRenderer.pageCount

                // Calcular altura estimada por página usando solo metadatos (sin asignar bitmaps)
                val defaultHeight = if (pageCount > 0) {
                    measureDisplayHeightOnWorker(activePdfRenderer, 0, displayWidth)
                } else {
                    (displayWidth * DEFAULT_A4_RATIO).roundToInt()
                }

                val preMeasuredHeights = SparseIntArray(2)
                var targetPageHeight = defaultHeight
                if (pageCount > 0) {
                    preMeasuredHeights.put(0, defaultHeight)
                    val safeTarget = targetPageToMeasure.coerceIn(0, pageCount - 1)
                    if (safeTarget != 0) {
                        targetPageHeight =
                            measureDisplayHeightOnWorker(activePdfRenderer, safeTarget, displayWidth)
                        preMeasuredHeights.put(safeTarget, targetPageHeight)
                    }
                }

                if (renderGeneration.get() != generation) {
                    activePdfRenderer.close()
                    pfd?.close()
                    tempFile?.delete()
                    return@execute
                }

                activeDescriptor = pfd
                activeRenderer = activePdfRenderer
                activeTempFile = tempFile

                mainHandler.post {
                    if (isDestroyed || renderGeneration.get() != generation) return@post
                    pageAdapter.setDocument(
                        pageCount = pageCount,
                        defaultHeightPx = defaultHeight,
                        knownHeights = preMeasuredHeights,
                        generation = generation
                    )
                    isActiveDocumentLoaded = true
                    if (pageCount > 0) {
                        val safePosition = tab.scrollPosition.coerceIn(0, pageCount - 1)
                        val rawOffset = if (safePosition == tab.scrollPosition) tab.scrollOffset else 0
                        // Limitar offset al alto real de la página (protege al rotar entre horizontal y vertical)
                        val minValidOffset = (-targetPageHeight + 1).coerceAtMost(0)
                        val safeOffset = rawOffset.coerceIn(minValidOffset, 0)
                        // Restauración inmediata de la posición exacta de lectura de esta pestaña
                        layoutManager.scrollToPositionWithOffset(safePosition, safeOffset)
                        recyclerPdfPages.post {
                            if (isDestroyed || renderGeneration.get() != generation) return@post
                            updateVisibleRange()
                            updatePageIndicator()
                            ensureVisiblePagesRendered()
                            scheduleAdjacentPrefetch(generation)
                        }
                    }
                    updateEmptyStateVisibility()
                    updatePageIndicator()
                }
            } catch (_: Exception) {
                try {
                    renderer?.close()
                } catch (_: Exception) {
                }
                try {
                    pfd?.close()
                } catch (_: Exception) {
                }
                try {
                    tempFile?.delete()
                } catch (_: Exception) {
                }
                val finalError = errorType
                mainHandler.post {
                    if (isDestroyed || renderGeneration.get() != generation) return@post
                    pageAdapter.clear()
                    tvPageIndicator.visibility = View.GONE
                    val errorMsg = when (finalError) {
                        OpenErrorType.PASSWORD_PROTECTED ->
                            getString(R.string.error_pdf_password, tab.title)
                        OpenErrorType.PERMISSION_DENIED ->
                            getString(R.string.error_pdf_permission, tab.title)
                        OpenErrorType.GENERIC ->
                            getString(R.string.error_open_pdf, tab.title)
                    }
                    Toast.makeText(this, errorMsg, Toast.LENGTH_LONG).show()
                }
            }
        }
    }

    private fun copyUriToTempFileOnWorker(uri: Uri): File? {
        return copyUriToPrivateDirOnWorker(uri, TEMP_PDF_DIR, "pdf_${System.currentTimeMillis()}.tmp")
    }

    private fun copyUriToPrivateDirOnWorker(uri: Uri, subDir: String, fileName: String): File? {
        val tempDir = File(cacheDir, subDir)
        if (!tempDir.exists()) {
            tempDir.mkdirs()
        }
        val outFile = File(tempDir, fileName)
        return try {
            contentResolver.openInputStream(uri)?.use { input ->
                FileOutputStream(outFile).use { output ->
                    val buffer = ByteArray(16 * 1024)
                    while (true) {
                        val read = input.read(buffer)
                        if (read <= 0) break
                        output.write(buffer, 0, read)
                    }
                    output.flush()
                }
            } ?: return null
            if (outFile.length() > 0L) outFile else {
                outFile.delete()
                null
            }
        } catch (_: Exception) {
            outFile.delete()
            null
        }
    }

    private fun cleanupStaleTempFilesOnWorker(keepExternalPaths: Set<String>) {
        try {
            val tempDir = File(cacheDir, TEMP_PDF_DIR)
            tempDir.listFiles()?.forEach { file ->
                if (file != activeTempFile) {
                    file.delete()
                }
            }
            val externalDir = File(cacheDir, EXTERNAL_TABS_CACHE_DIR)
            externalDir.listFiles()?.forEach { file ->
                if (file.absolutePath !in keepExternalPaths) {
                    file.delete()
                }
            }
        } catch (_: Exception) {
        }
    }

    private fun recycleScratchBitmapOnWorker() {
        try {
            scratchRenderBitmap?.let { if (!it.isRecycled) it.recycle() }
        } catch (_: Exception) {
        } finally {
            scratchRenderBitmap = null
        }
    }

    private fun openPdfDescriptor(uri: Uri): ParcelFileDescriptor? {
        return if (uri.scheme == ContentResolver.SCHEME_FILE) {
            val path = uri.path ?: return null
            ParcelFileDescriptor.open(File(path), ParcelFileDescriptor.MODE_READ_ONLY)
        } else {
            contentResolver.openFileDescriptor(uri, "r")
        }
    }

    private fun measureDisplayHeightOnWorker(
        renderer: PdfRenderer,
        pageIndex: Int,
        displayWidthPx: Int
    ): Int {
        return renderer.openPage(pageIndex).use { page ->
            val pageW = page.width.coerceAtLeast(1)
            val pageH = page.height.coerceAtLeast(1)
            ((displayWidthPx.toLong() * pageH) / pageW)
                .toInt()
                .coerceIn(1, MAX_DISPLAY_HEIGHT_PX)
        }
    }

    private fun closeNativeDocumentOnWorker() {
        recycleScratchBitmapOnWorker()
        try {
            activeRenderer?.close()
        } catch (_: Exception) {
        } finally {
            activeRenderer = null
        }
        try {
            activeDescriptor?.close()
        } catch (_: Exception) {
        } finally {
            activeDescriptor = null
        }
        try {
            activeTempFile?.delete()
        } catch (_: Exception) {
        } finally {
            activeTempFile = null
        }
    }

    private fun clearRenderQueues() {
        synchronized(renderQueueLock) {
            visibleRenderQueue.clear()
            prefetchRenderQueue.clear()
        }
    }

    private fun requestPageRender(pageIndex: Int, generation: Int, highPriority: Boolean = true) {
        if (generation != renderGeneration.get()) return
        val cached = bitmapCache.get(pageIndex)
        if (cached != null && !cached.isRecycled) return

        var shouldStartWorker = false
        synchronized(renderQueueLock) {
            if (highPriority) {
                prefetchRenderQueue.remove(pageIndex)
                visibleRenderQueue.add(pageIndex)
            } else if (pageIndex !in visibleRenderQueue) {
                prefetchRenderQueue.add(pageIndex)
            }
            if (!isRenderWorkerActive) {
                isRenderWorkerActive = true
                shouldStartWorker = true
            }
        }
        if (shouldStartWorker) {
            pdfExecutor.execute { drainRenderQueue() }
        }
    }

    private fun scheduleAdjacentPrefetch(generation: Int) {
        if (generation != renderGeneration.get()) return
        val total = pageAdapter.itemCount
        if (total <= 1) return
        val vStart = visibleRangeStart.get()
        val vEnd = visibleRangeEnd.get()
        if (vStart < 0 || vEnd < 0) return

        if (vEnd + 1 < total) {
            requestPageRender(vEnd + 1, generation, highPriority = false)
        }
        if (vStart - 1 >= 0) {
            requestPageRender(vStart - 1, generation, highPriority = false)
        }
        if (!isLowRamMode &&
            bitmapCache.maxSize() >= PREFETCH_TWO_AHEAD_THRESHOLD_KB &&
            vEnd + 2 < total
        ) {
            requestPageRender(vEnd + 2, generation, highPriority = false)
        }
    }

    private fun drainRenderQueue() {
        while (true) {
            val generation = renderGeneration.get()
            var pageToRender = -1
            var isPrefetch = false

            synchronized(renderQueueLock) {
                val vStart = visibleRangeStart.get()
                val vEnd = visibleRangeEnd.get()

                pageToRender = pickNextVisibleLocked(vStart, vEnd)
                if (pageToRender == -1) {
                    pageToRender = pickNextPrefetchLocked(vStart, vEnd)
                    isPrefetch = true
                }
                if (pageToRender == -1) {
                    isRenderWorkerActive = false
                    return
                }
            }

            renderSinglePageOnWorker(pageToRender, generation, isPrefetch)
        }
    }

    private fun pickNextVisibleLocked(vStart: Int, vEnd: Int): Int {
        if (visibleRenderQueue.isEmpty()) return -1
        if (vStart >= 0 && vEnd >= 0) {
            val iter = visibleRenderQueue.iterator()
            while (iter.hasNext()) {
                val p = iter.next()
                if (p < vStart - 1 || p > vEnd + 1) {
                    iter.remove()
                }
            }
            for (p in visibleRenderQueue) {
                if (p in vStart..vEnd) {
                    visibleRenderQueue.remove(p)
                    return p
                }
            }
        }
        val first = visibleRenderQueue.firstOrNull() ?: return -1
        visibleRenderQueue.remove(first)
        return first
    }

    private fun pickNextPrefetchLocked(vStart: Int, vEnd: Int): Int {
        if (prefetchRenderQueue.isEmpty()) return -1
        if (vStart >= 0 && vEnd >= 0) {
            val iter = prefetchRenderQueue.iterator()
            while (iter.hasNext()) {
                val p = iter.next()
                if (p < vStart - 2 || p > vEnd + 2) {
                    iter.remove()
                }
            }
        }
        val first = prefetchRenderQueue.firstOrNull() ?: return -1
        prefetchRenderQueue.remove(first)
        return first
    }

    private fun obtainScratchBitmapOnWorker(width: Int, height: Int): Bitmap {
        val existing = scratchRenderBitmap
        if (existing != null && !existing.isRecycled && existing.width == width && existing.height == height) {
            return existing
        }
        if (existing != null && !existing.isRecycled) {
            existing.recycle()
        }
        val fresh = createBitmap(width, height, Bitmap.Config.ARGB_8888)
        scratchRenderBitmap = fresh
        return fresh
    }

    private fun renderSinglePageOnWorker(pageIndex: Int, generation: Int, isPrefetch: Boolean) {
        if (renderGeneration.get() != generation) return
        val renderer = activeRenderer ?: return
        if (pageIndex !in 0 until renderer.pageCount) return

        val targetRenderWidth = renderPageWidthPx
        val targetDisplayWidth = displayPageWidthPx
        var compactBitmap: Bitmap? = null
        var displayHeightPx = 0

        try {
            renderer.openPage(pageIndex).use { page ->
                if (renderGeneration.get() != generation) return@use

                val pageW = page.width.coerceAtLeast(1)
                val pageH = page.height.coerceAtLeast(1)

                val bitmapWidth = targetRenderWidth.coerceAtLeast(1)
                val bitmapHeight = ((bitmapWidth.toLong() * pageH) / pageW)
                    .toInt()
                    .coerceIn(1, MAX_RENDER_HEIGHT_PX)

                displayHeightPx = ((targetDisplayWidth.toLong() * pageH) / pageW)
                    .toInt()
                    .coerceIn(1, MAX_DISPLAY_HEIGHT_PX)

                // Render en buffer ARGB_8888 reutilizable y conversión a RGB_565 (50% menos RAM por página)
                val scratch = obtainScratchBitmapOnWorker(bitmapWidth, bitmapHeight)
                scratch.eraseColor(Color.WHITE)
                page.render(scratch, null, null, PdfRenderer.Page.RENDER_MODE_FOR_DISPLAY)
                compactBitmap = scratch.copy(Bitmap.Config.RGB_565, false)
            }
        } catch (_: OutOfMemoryError) {
            compactBitmap?.recycle()
            compactBitmap = null
        } catch (_: Exception) {
            compactBitmap?.recycle()
            compactBitmap = null
        }

        val finalBitmap = compactBitmap ?: return
        if (renderGeneration.get() != generation) {
            if (!finalBitmap.isRecycled) {
                finalBitmap.recycle()
            }
            return
        }

        mainHandler.post {
            if (isDestroyed || renderGeneration.get() != generation) {
                if (!finalBitmap.isRecycled) {
                    finalBitmap.recycle()
                }
                return@post
            }
            if (finalBitmap.isRecycled) return@post

            // Enlazar primero al ViewHolder visible antes de insertar en LruCache:
            // así LruCache nunca reciclará un bitmap que acaba de mostrarse en pantalla.
            pageAdapter.onPageBitmapReady(pageIndex, generation, finalBitmap, displayHeightPx)
            bitmapCache.put(pageIndex, finalBitmap)

            if (!isPrefetch) {
                scheduleAdjacentPrefetch(generation)
            }
        }
    }

    private fun bindBitmapToView(imageView: ImageView, bitmap: Bitmap): Boolean {
        unbindBitmapFromView(imageView)
        if (bitmap.isRecycled) return false
        boundBitmaps[imageView] = bitmap
        imageView.setImageBitmap(bitmap)
        return true
    }

    private fun unbindBitmapFromView(imageView: ImageView) {
        imageView.setImageDrawable(null)
        val previous = boundBitmaps.remove(imageView) ?: return
        if (previous in pendingRecycleBitmaps && !isBitmapBoundElsewhere(previous)) {
            pendingRecycleBitmaps.remove(previous)
            if (!previous.isRecycled) {
                previous.recycle()
            }
        }
    }

    private fun recycleBitmapIfUnused(bitmap: Bitmap) {
        if (bitmap.isRecycled) return
        if (isBitmapBoundElsewhere(bitmap)) {
            pendingRecycleBitmaps.add(bitmap)
        } else {
            pendingRecycleBitmaps.remove(bitmap)
            bitmap.recycle()
        }
    }

    private fun isBitmapBoundElsewhere(bitmap: Bitmap): Boolean {
        for (bound in boundBitmaps.values) {
            if (bound === bitmap) return true
        }
        return false
    }

    private fun clearAllBitmapsImmediate() {
        val views = boundBitmaps.keys.toList()
        for (imageView in views) {
            imageView.setImageDrawable(null)
        }
        boundBitmaps.clear()

        if (::bitmapCache.isInitialized) {
            bitmapCache.evictAll()
        }

        val leftovers = pendingRecycleBitmaps.toList()
        pendingRecycleBitmaps.clear()
        for (bitmap in leftovers) {
            if (!bitmap.isRecycled) {
                bitmap.recycle()
            }
        }
    }

    private fun restoreTabsState(savedInstanceState: Bundle) {
        val uriStrings = savedInstanceState.getStringArrayList(STATE_URIS) ?: return
        if (uriStrings.isEmpty()) return
        val titles = savedInstanceState.getStringArrayList(STATE_TITLES)
        val sizes = savedInstanceState.getLongArray(STATE_SIZES)
        val cachePaths = savedInstanceState.getStringArrayList(STATE_CACHE_PATHS)
        val positions = savedInstanceState.getIntArray(STATE_POSITIONS)
        val offsets = savedInstanceState.getIntArray(STATE_OFFSETS)
        val savedActive = savedInstanceState.getInt(STATE_ACTIVE_INDEX, 0)

        isUpdatingTabs = true
        try {
            openTabs.clear()
            tabLayout.removeAllTabs()
            for (i in uriStrings.indices) {
                val uri = Uri.parse(uriStrings[i])
                val savedTitle = titles?.getOrNull(i)
                val savedSize = sizes?.getOrNull(i) ?: -1L
                val savedCache = cachePaths?.getOrNull(i)?.takeIf { it.isNotBlank() }
                val metadata = if (savedTitle != null) {
                    PdfMetadata(savedTitle, savedSize)
                } else {
                    resolvePdfMetadata(uri)
                }
                val pos = positions?.getOrNull(i) ?: 0
                val off = offsets?.getOrNull(i) ?: 0
                val pdfTab = PdfTab(
                    id = nextTabId++,
                    uri = uri,
                    title = metadata.title,
                    fileSizeBytes = metadata.sizeBytes,
                    privateCachePath = savedCache,
                    scrollPosition = pos,
                    scrollOffset = off
                )
                openTabs.add(pdfTab)
                addTabToLayout(pdfTab)
            }
            activeTabIndex = savedActive.coerceIn(0, openTabs.lastIndex)
            tabLayout.getTabAt(activeTabIndex)?.select()
        } finally {
            isUpdatingTabs = false
        }

        openActiveDocument()
    }

    private fun persistTabsSession() {
        val prefs = getSharedPreferences(PREFS_SESSION, MODE_PRIVATE)
        if (openTabs.isEmpty()) {
            prefs.edit { clear() }
            return
        }
        val array = JSONArray()
        for (tab in openTabs) {
            val obj = JSONObject()
                .put("u", tab.uri.toString())
                .put("t", tab.title)
                .put("s", tab.fileSizeBytes)
                .put("c", tab.privateCachePath.orEmpty())
                .put("p", tab.scrollPosition)
                .put("o", tab.scrollOffset)
            array.put(obj)
        }
        prefs.edit {
            putString(PREF_KEY_TABS_JSON, array.toString())
            putInt(PREF_KEY_ACTIVE_INDEX, activeTabIndex)
            putLong(PREF_KEY_APP_UPDATE_TIME, getAppUpdateStamp())
        }
    }

    private fun restorePersistedSession(openActiveImmediately: Boolean) {
        val prefs = getSharedPreferences(PREFS_SESSION, MODE_PRIVATE)
        val currentUpdateTime = getAppUpdateStamp()
        val savedUpdateTime = prefs.getLong(PREF_KEY_APP_UPDATE_TIME, -1L)
        if (savedUpdateTime == -1L ||
            (currentUpdateTime > 0L && savedUpdateTime != currentUpdateTime)
        ) {
            // La app fue actualizada o reinstalada: iniciar limpia desde 0 sin mostrar errores
            prefs.edit { clear() }
            return
        }

        val rawJson = prefs.getString(PREF_KEY_TABS_JSON, null) ?: return
        val savedActive = prefs.getInt(PREF_KEY_ACTIVE_INDEX, 0)

        try {
            val array = JSONArray(rawJson)
            if (array.length() == 0) return

            val persistedReadUris = try {
                contentResolver.persistedUriPermissions
                    .filter { it.isReadPermission }
                    .map { it.uri }
                    .toSet()
            } catch (_: Exception) {
                emptySet()
            }

            var skippedInvalid = false
            isUpdatingTabs = true
            try {
                openTabs.clear()
                tabLayout.removeAllTabs()
                for (i in 0 until array.length()) {
                    val obj = array.optJSONObject(i) ?: continue
                    val uriStr = obj.optString("u", "")
                    if (uriStr.isBlank()) continue
                    val uri = Uri.parse(uriStr)
                    val cachePath = obj.optString("c", "").takeIf { it.isNotBlank() }

                    // Validar silenciosamente que el archivo/caché siga existiendo y sea legible
                    if (!isRestorableTabAccessible(uri, cachePath, persistedReadUris)) {
                        skippedInvalid = true
                        continue
                    }

                    val title = obj.optString("t", "").ifBlank { resolvePdfMetadata(uri).title }
                    val size = obj.optLong("s", -1L)
                    val pos = obj.optInt("p", 0).coerceAtLeast(0)
                    val off = obj.optInt("o", 0).coerceAtMost(0)
                    val pdfTab = PdfTab(
                        id = nextTabId++,
                        uri = uri,
                        title = title,
                        fileSizeBytes = size,
                        privateCachePath = cachePath,
                        scrollPosition = pos,
                        scrollOffset = off
                    )
                    openTabs.add(pdfTab)
                    addTabToLayout(pdfTab)
                }
                if (openTabs.isNotEmpty()) {
                    activeTabIndex = savedActive.coerceIn(0, openTabs.lastIndex)
                    tabLayout.getTabAt(activeTabIndex)?.select()
                } else {
                    activeTabIndex = -1
                }
            } finally {
                isUpdatingTabs = false
            }

            if (openTabs.isEmpty()) {
                prefs.edit { clear() }
                return
            }
            if (skippedInvalid) {
                persistTabsSession()
            }
            if (openActiveImmediately) {
                openActiveDocument()
            }
        } catch (_: Exception) {
            prefs.edit { clear() }
        }
    }

    private fun isRestorableTabAccessible(
        uri: Uri,
        cachePath: String?,
        persistedReadUris: Set<Uri>
    ): Boolean {
        if (cachePath != null) {
            val cachedFile = File(cachePath)
            return cachedFile.exists() && cachedFile.length() > 0L
        }
        if (uri.scheme == ContentResolver.SCHEME_FILE) {
            val file = uri.path?.let { File(it) } ?: return false
            return file.exists() && file.canRead() && file.length() > 0L
        }
        if (uri !in persistedReadUris) {
            // URI temporal sin caché privada local -> ya no es confiable tras reinicio
            return false
        }
        return try {
            contentResolver.openFileDescriptor(uri, "r")?.use { true } ?: false
        } catch (_: Exception) {
            false
        }
    }

    private fun getAppUpdateStamp(): Long {
        return try {
            val info = if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU) {
                packageManager.getPackageInfo(packageName, PackageManager.PackageInfoFlags.of(0))
            } else {
                @Suppress("DEPRECATION")
                packageManager.getPackageInfo(packageName, 0)
            }
            info.lastUpdateTime
        } catch (_: Exception) {
            0L
        }
    }

    private fun updateEmptyStateVisibility() {
        val hasTabs = openTabs.isNotEmpty()
        emptyStateContainer.visibility = if (hasTabs) View.GONE else View.VISIBLE
        recyclerPdfPages.visibility = if (hasTabs) View.VISIBLE else View.GONE
        btnTabList.visibility = if (hasTabs) View.VISIBLE else View.GONE
        tvTabCount.text = openTabs.size.toString()
        if (hasTabs) {
            updateAllTabWidths()
        } else {
            tvPageIndicator.visibility = View.GONE
        }
    }

    private fun updateVisibleRange() {
        val first = layoutManager.findFirstVisibleItemPosition()
        val last = layoutManager.findLastVisibleItemPosition()
        if (first != RecyclerView.NO_POSITION && last != RecyclerView.NO_POSITION) {
            visibleRangeStart.set(first)
            visibleRangeEnd.set(last)
        }
    }

    private fun ensureVisiblePagesRendered() {
        val gen = renderGeneration.get()
        for (i in 0 until recyclerPdfPages.childCount) {
            val child = recyclerPdfPages.getChildAt(i) ?: continue
            val holder = recyclerPdfPages.getChildViewHolder(child) as? PdfPageAdapter.PageViewHolder
                ?: continue
            pageAdapter.ensureHolderRendered(holder, gen)
        }
    }

    private fun updatePageIndicator() {
        val total = pageAdapter.itemCount
        if (total <= 0) {
            tvPageIndicator.visibility = View.GONE
            return
        }
        val centerY = recyclerPdfPages.height / 2
        var currentPage = RecyclerView.NO_POSITION
        for (i in 0 until recyclerPdfPages.childCount) {
            val child = recyclerPdfPages.getChildAt(i) ?: continue
            if (child.top <= centerY && child.bottom >= centerY) {
                currentPage = recyclerPdfPages.getChildAdapterPosition(child)
                break
            }
        }
        if (currentPage == RecyclerView.NO_POSITION) {
            currentPage = layoutManager.findFirstVisibleItemPosition()
        }
        if (currentPage == RecyclerView.NO_POSITION) return
        tvPageIndicator.text = getString(R.string.page_counter, currentPage + 1, total)
        tvPageIndicator.visibility = View.VISIBLE
    }

    private fun resolvePdfMetadata(uri: Uri): PdfMetadata {
        var displayName: String? = null
        var sizeBytes = -1L

        if (uri.scheme == ContentResolver.SCHEME_CONTENT) {
            try {
                contentResolver.query(
                    uri,
                    arrayOf(OpenableColumns.DISPLAY_NAME, OpenableColumns.SIZE),
                    null,
                    null,
                    null
                )?.use { cursor ->
                    if (cursor.moveToFirst()) {
                        val nameIdx = cursor.getColumnIndex(OpenableColumns.DISPLAY_NAME)
                        if (nameIdx >= 0 && !cursor.isNull(nameIdx)) {
                            displayName = cursor.getString(nameIdx)
                        }
                        val sizeIdx = cursor.getColumnIndex(OpenableColumns.SIZE)
                        if (sizeIdx >= 0 && !cursor.isNull(sizeIdx)) {
                            sizeBytes = cursor.getLong(sizeIdx)
                        }
                    }
                }
            } catch (_: Exception) {
                // Fallback por segmento de ruta
            }
        } else if (uri.scheme == ContentResolver.SCHEME_FILE) {
            uri.path?.let { path ->
                val file = File(path)
                if (file.exists()) {
                    displayName = file.name
                    sizeBytes = file.length()
                }
            }
        }

        val fallbackName = uri.lastPathSegment
            ?.substringAfterLast('/')
            ?.substringAfterLast(':')
            ?.takeIf { it.isNotBlank() }
            ?: "Documento.pdf"

        return PdfMetadata(
            title = displayName?.takeIf { it.isNotBlank() } ?: fallbackName,
            sizeBytes = sizeBytes
        )
    }

    private fun resolveThemeColor(attrRes: Int): Int {
        val typedValue = TypedValue()
        return if (theme.resolveAttribute(attrRes, typedValue, true)) {
            typedValue.data
        } else {
            Color.BLACK
        }
    }

    private fun dpToPx(dp: Int): Int {
        return (dp * resources.displayMetrics.density).roundToInt()
    }

    private inner class PdfPageAdapter : RecyclerView.Adapter<PdfPageAdapter.PageViewHolder>() {

        private var pageCount: Int = 0
        private var defaultPageHeightPx: Int = 1
        private var documentGeneration: Int = -1
        private val pageHeights = SparseIntArray()
        private val liveHolders = HashSet<PageViewHolder>()

        @SuppressLint("NotifyDataSetChanged")
        fun setDocument(
            pageCount: Int,
            defaultHeightPx: Int,
            knownHeights: SparseIntArray,
            generation: Int
        ) {
            this.pageCount = pageCount
            this.defaultPageHeightPx = defaultHeightPx.coerceAtLeast(1)
            this.documentGeneration = generation
            this.pageHeights.clear()
            for (i in 0 until knownHeights.size) {
                this.pageHeights.put(knownHeights.keyAt(i), knownHeights.valueAt(i))
            }
            notifyDataSetChanged()
        }

        @SuppressLint("NotifyDataSetChanged")
        fun clear() {
            if (pageCount == 0 && pageHeights.isEmpty()) return
            pageCount = 0
            documentGeneration = -1
            pageHeights.clear()
            liveHolders.clear()
            notifyDataSetChanged()
        }

        fun onPageBitmapReady(
            pageIndex: Int,
            generation: Int,
            bitmap: Bitmap,
            displayHeightPx: Int
        ) {
            if (generation != documentGeneration || pageIndex !in 0 until pageCount) return
            if (displayHeightPx > 0) {
                pageHeights.put(pageIndex, displayHeightPx)
            }

            val targetHeight = pageHeights.get(pageIndex, defaultPageHeightPx)
            val primaryHolder =
                recyclerPdfPages.findViewHolderForAdapterPosition(pageIndex) as? PageViewHolder
            if (primaryHolder != null &&
                primaryHolder.boundPageIndex == pageIndex &&
                primaryHolder.boundGeneration == generation
            ) {
                applyPageHeight(primaryHolder.ivPdfPage, targetHeight)
                if (bindBitmapToView(primaryHolder.ivPdfPage, bitmap)) {
                    primaryHolder.tvPagePlaceholder.visibility = View.GONE
                }
                return
            }

            for (holder in liveHolders) {
                if (holder.boundPageIndex == pageIndex && holder.boundGeneration == generation) {
                    applyPageHeight(holder.ivPdfPage, targetHeight)
                    if (bindBitmapToView(holder.ivPdfPage, bitmap)) {
                        holder.tvPagePlaceholder.visibility = View.GONE
                    }
                    return
                }
            }
        }

        fun ensureHolderRendered(holder: PageViewHolder, generation: Int) {
            val pos = holder.boundPageIndex
            if (generation != documentGeneration || holder.boundGeneration != generation) return
            if (pos !in 0 until pageCount) return
            if (holder.ivPdfPage.drawable != null) return

            val cached = bitmapCache.get(pos)
            if (cached != null && !cached.isRecycled) {
                if (bindBitmapToView(holder.ivPdfPage, cached)) {
                    holder.tvPagePlaceholder.visibility = View.GONE
                }
            } else {
                holder.tvPagePlaceholder.text = getString(R.string.page_placeholder, pos + 1)
                holder.tvPagePlaceholder.visibility = View.VISIBLE
                requestPageRender(pos, generation)
            }
        }

        override fun onCreateViewHolder(parent: ViewGroup, viewType: Int): PageViewHolder {
            val view = LayoutInflater.from(parent.context)
                .inflate(R.layout.item_pdf_page, parent, false)
            return PageViewHolder(view)
        }

        override fun onBindViewHolder(holder: PageViewHolder, position: Int) {
            holder.boundPageIndex = position
            holder.boundGeneration = documentGeneration
            liveHolders.add(holder)

            val expectedHeight = pageHeights.get(position, defaultPageHeightPx)
            applyPageHeight(holder.ivPdfPage, expectedHeight)

            val cached = bitmapCache.get(position)
            if (cached != null && !cached.isRecycled && bindBitmapToView(holder.ivPdfPage, cached)) {
                holder.tvPagePlaceholder.visibility = View.GONE
            } else {
                unbindBitmapFromView(holder.ivPdfPage)
                holder.tvPagePlaceholder.text = getString(R.string.page_placeholder, position + 1)
                holder.tvPagePlaceholder.visibility = View.VISIBLE
                requestPageRender(position, documentGeneration)
            }
        }

        override fun onViewAttachedToWindow(holder: PageViewHolder) {
            super.onViewAttachedToWindow(holder)
            ensureHolderRendered(holder, documentGeneration)
        }

        override fun onViewRecycled(holder: PageViewHolder) {
            liveHolders.remove(holder)
            holder.boundPageIndex = RecyclerView.NO_POSITION
            unbindBitmapFromView(holder.ivPdfPage)
            super.onViewRecycled(holder)
        }

        override fun getItemCount(): Int = pageCount

        private fun applyPageHeight(imageView: ImageView, heightPx: Int) {
            val lp = imageView.layoutParams
            if (lp.height != heightPx) {
                lp.height = heightPx
                imageView.layoutParams = lp
            }
        }

        inner class PageViewHolder(itemView: View) : RecyclerView.ViewHolder(itemView) {
            val ivPdfPage: ImageView = itemView.findViewById(R.id.ivPdfPage)
            val tvPagePlaceholder: TextView = itemView.findViewById(R.id.tvPagePlaceholder)
            var boundPageIndex: Int = RecyclerView.NO_POSITION
            var boundGeneration: Int = -1
        }
    }

    private inner class TabsListAdapter(
        private val onSelectTab: (PdfTab) -> Unit,
        private val onCloseTab: (PdfTab) -> Unit
    ) : RecyclerView.Adapter<TabsListAdapter.TabRowViewHolder>() {

        private var items: List<PdfTab> = emptyList()
        private var activeTabId: Long = -1L

        @SuppressLint("NotifyDataSetChanged")
        fun submit(newItems: List<PdfTab>, activeId: Long) {
            items = newItems
            activeTabId = activeId
            notifyDataSetChanged()
        }

        override fun onCreateViewHolder(parent: ViewGroup, viewType: Int): TabRowViewHolder {
            val view = LayoutInflater.from(parent.context)
                .inflate(R.layout.item_tab_list_row, parent, false)
            return TabRowViewHolder(view)
        }

        override fun onBindViewHolder(holder: TabRowViewHolder, position: Int) {
            val tab = items[position]
            val isActive = tab.id == activeTabId
            val currentPageNumber = tab.scrollPosition + 1

            holder.tvTitle.text = tab.title
            holder.tvTitle.setTypeface(null, if (isActive) Typeface.BOLD else Typeface.NORMAL)
            holder.tvSubtitle.text = if (isActive) {
                getString(R.string.tab_row_page_active, currentPageNumber)
            } else {
                getString(R.string.tab_row_page, currentPageNumber)
            }
            holder.viewActiveIndicator.visibility = if (isActive) View.VISIBLE else View.INVISIBLE

            holder.itemView.setOnClickListener { onSelectTab(tab) }
            holder.btnClose.setOnClickListener { onCloseTab(tab) }
        }

        override fun getItemCount(): Int = items.size

        inner class TabRowViewHolder(itemView: View) : RecyclerView.ViewHolder(itemView) {
            val viewActiveIndicator: View = itemView.findViewById(R.id.viewActiveIndicator)
            val tvTitle: TextView = itemView.findViewById(R.id.tvTabRowTitle)
            val tvSubtitle: TextView = itemView.findViewById(R.id.tvTabRowSubtitle)
            val btnClose: TextView = itemView.findViewById(R.id.btnCloseTabRow)
        }
    }

    private companion object {
        private const val STATE_URIS = "state_uris"
        private const val STATE_TITLES = "state_titles"
        private const val STATE_SIZES = "state_sizes"
        private const val STATE_CACHE_PATHS = "state_cache_paths"
        private const val STATE_POSITIONS = "state_positions"
        private const val STATE_OFFSETS = "state_offsets"
        private const val STATE_ACTIVE_INDEX = "state_active_index"

        private const val PREFS_SESSION = "pdf_multi_viewer_session"
        private const val PREF_KEY_TABS_JSON = "tabs_json"
        private const val PREF_KEY_ACTIVE_INDEX = "active_index"
        private const val PREF_KEY_APP_UPDATE_TIME = "app_update_time"
        private const val TEMP_PDF_DIR = "pdf_temp"
        private const val EXTERNAL_TABS_CACHE_DIR = "external_tabs"

        private const val TRIM_MEMORY_RUNNING_LOW_VALUE = 10
        private const val LOW_RAM_HEAP_THRESHOLD_MB = 192L

        private const val DEFAULT_A4_RATIO = 1.414f
        private const val MAX_RENDER_WIDTH_PX = 1200
        private const val MAX_RENDER_WIDTH_LOW_RAM_PX = 1080
        private const val MAX_RENDER_HEIGHT_PX = 4096
        private const val MAX_DISPLAY_HEIGHT_PX = 6144
        private const val MIN_CACHE_KB = 20 * 1024
        private const val MAX_CACHE_KB = 40 * 1024
        private const val MIN_CACHE_LOW_RAM_KB = 12 * 1024
        private const val MAX_CACHE_LOW_RAM_KB = 24 * 1024
        private const val PREFETCH_TWO_AHEAD_THRESHOLD_KB = 28 * 1024
        private const val MIN_TAB_TITLE_WIDTH_DP = 48
        private const val MAX_TAB_TITLE_WIDTH_DP = 176
    }
}
