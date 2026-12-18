package com.terciasrl.pdfmultiviewer

import android.animation.ValueAnimator
import android.content.Context
import android.util.AttributeSet
import android.view.GestureDetector
import android.view.MotionEvent
import android.view.ScaleGestureDetector
import android.view.animation.DecelerateInterpolator
import android.widget.FrameLayout
import androidx.core.view.isNotEmpty
import androidx.recyclerview.widget.RecyclerView
import kotlin.math.roundToInt

/**
 * Contenedor ultraliviano con zoom por pellizco y doble toque para un RecyclerView de páginas PDF.
 * Aplica escala y desplazamiento sobre el RecyclerView hijo (acelerado por GPU, 0 bytes extra de RAM)
 * manteniendo intactas las coordenadas locales del contenedor para evitar saltos o vibraciones.
 */
class ZoomablePdfContainer @JvmOverloads constructor(
    context: Context,
    attrs: AttributeSet? = null,
    defStyleAttr: Int = 0
) : FrameLayout(context, attrs, defStyleAttr) {

    private var currentScale: Float = MIN_SCALE
    private var panX: Float = 0f
    private var panY: Float = 0f

    private var activePointerId: Int = MotionEvent.INVALID_POINTER_ID
    private var lastTouchX: Float = 0f
    private var lastTouchY: Float = 0f
    private var isMultiTouchActive: Boolean = false
    private var zoomAnimator: ValueAnimator? = null

    private val targetRecyclerView: RecyclerView?
        get() = if (isNotEmpty()) getChildAt(0) as? RecyclerView else null

    private val scaleDetector = ScaleGestureDetector(
        context,
        object : ScaleGestureDetector.SimpleOnScaleGestureListener() {
            override fun onScaleBegin(detector: ScaleGestureDetector): Boolean {
                cancelZoomAnimation()
                isMultiTouchActive = true
                return true
            }

            override fun onScale(detector: ScaleGestureDetector): Boolean {
                val prevScale = currentScale
                val newScale = (prevScale * detector.scaleFactor).coerceIn(MIN_SCALE, MAX_SCALE)
                if (newScale == prevScale) return true

                val cx = width / 2f
                val cy = height / 2f
                val ratio = newScale / prevScale
                panX = (detector.focusX - cx) - ((detector.focusX - cx) - panX) * ratio
                panY = (detector.focusY - cy) - ((detector.focusY - cy) - panY) * ratio
                currentScale = newScale
                clampPan()
                applyTransform()
                return true
            }

            override fun onScaleEnd(detector: ScaleGestureDetector) {
                if (currentScale < SNAP_RESET_THRESHOLD) {
                    animateTo(MIN_SCALE, 0f, 0f)
                }
            }
        }
    )

    private val gestureDetector = GestureDetector(
        context,
        object : GestureDetector.SimpleOnGestureListener() {
            override fun onDoubleTap(e: MotionEvent): Boolean {
                if (width <= 0 || height <= 0) return false
                if (currentScale > SNAP_RESET_THRESHOLD) {
                    animateTo(MIN_SCALE, 0f, 0f)
                } else {
                    val targetScale = DOUBLE_TAP_SCALE
                    val rawPanX = ((width / 2f) - e.x) * (targetScale - 1f)
                    val rawPanY = ((height / 2f) - e.y) * (targetScale - 1f)
                    val maxX = maxPanX(targetScale)
                    val maxY = maxPanY(targetScale)
                    animateTo(
                        targetScale,
                        rawPanX.coerceIn(-maxX, maxX),
                        rawPanY.coerceIn(-maxY, maxY)
                    )
                }
                return true
            }
        }
    )

    fun resetZoom() {
        cancelZoomAnimation()
        currentScale = MIN_SCALE
        panX = 0f
        panY = 0f
        isMultiTouchActive = false
        activePointerId = MotionEvent.INVALID_POINTER_ID
        applyTransform()
    }

    override fun onDetachedFromWindow() {
        cancelZoomAnimation()
        super.onDetachedFromWindow()
    }

    override fun onSizeChanged(w: Int, h: Int, oldw: Int, oldh: Int) {
        super.onSizeChanged(w, h, oldw, oldh)
        targetRecyclerView?.let { rv ->
            rv.pivotX = w / 2f
            rv.pivotY = h / 2f
        }
        clampPan()
        applyTransform()
    }

    override fun dispatchTouchEvent(ev: MotionEvent): Boolean {
        val rv = targetRecyclerView ?: return super.dispatchTouchEvent(ev)
        if (rv.visibility != VISIBLE) return super.dispatchTouchEvent(ev)

        scaleDetector.onTouchEvent(ev)
        gestureDetector.onTouchEvent(ev)

        val action = ev.actionMasked
        if (ev.pointerCount >= 2 || scaleDetector.isInProgress) {
            if (!isMultiTouchActive) {
                isMultiTouchActive = true
                sendCancelToChild(ev)
            }
            if (action == MotionEvent.ACTION_UP || action == MotionEvent.ACTION_CANCEL) {
                isMultiTouchActive = false
                activePointerId = MotionEvent.INVALID_POINTER_ID
            }
            return true
        }

        if (isMultiTouchActive) {
            // Esperar a que se levante el último dedo después de pellizcar para evitar saltos bruscos
            if (action == MotionEvent.ACTION_UP || action == MotionEvent.ACTION_CANCEL) {
                isMultiTouchActive = false
                activePointerId = MotionEvent.INVALID_POINTER_ID
            } else if (action == MotionEvent.ACTION_POINTER_UP) {
                val liftedIndex = ev.actionIndex
                val remainingIndex = if (liftedIndex == 0) 1 else 0
                if (remainingIndex < ev.pointerCount) {
                    activePointerId = ev.getPointerId(remainingIndex)
                    lastTouchX = ev.getX(remainingIndex)
                    lastTouchY = ev.getY(remainingIndex)
                }
            }
            return true
        }

        // En zoom 1x delegar 100% al RecyclerView nativo (scroll, fling y scrollbar sin fricción)
        if (currentScale <= SNAP_RESET_THRESHOLD) {
            return super.dispatchTouchEvent(ev)
        }

        // Con zoom activo (> 1x), gestionar paneo horizontal/vertical y continuar scroll en los bordes
        when (action) {
            MotionEvent.ACTION_DOWN -> {
                cancelZoomAnimation()
                activePointerId = ev.getPointerId(0)
                lastTouchX = ev.getX(0)
                lastTouchY = ev.getY(0)
                sendCancelToChild(ev)
            }
            MotionEvent.ACTION_MOVE -> {
                val pointerIndex = ev.findPointerIndex(activePointerId)
                if (pointerIndex >= 0) {
                    val x = ev.getX(pointerIndex)
                    val y = ev.getY(pointerIndex)
                    val dx = x - lastTouchX
                    val dy = y - lastTouchY
                    lastTouchX = x
                    lastTouchY = y

                    val maxX = maxPanX(currentScale)
                    val maxY = maxPanY(currentScale)
                    panX = (panX + dx).coerceIn(-maxX, maxX)

                    val desiredPanY = panY + dy
                    val clampedPanY = desiredPanY.coerceIn(-maxY, maxY)
                    val overflowY = desiredPanY - clampedPanY
                    panY = clampedPanY
                    applyTransform()

                    if (overflowY != 0f) {
                        val scrollDelta = (-overflowY / currentScale).roundToInt()
                        if (scrollDelta != 0) {
                            rv.scrollBy(0, scrollDelta)
                        }
                    }
                }
            }
            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                activePointerId = MotionEvent.INVALID_POINTER_ID
            }
        }
        return true
    }

    private fun sendCancelToChild(ev: MotionEvent) {
        val cancelEvent = MotionEvent.obtain(ev)
        cancelEvent.action = MotionEvent.ACTION_CANCEL
        super.dispatchTouchEvent(cancelEvent)
        cancelEvent.recycle()
    }

    private fun animateTo(targetScale: Float, targetPanX: Float, targetPanY: Float) {
        cancelZoomAnimation()
        val startScale = currentScale
        val startPanX = panX
        val startPanY = panY

        zoomAnimator = ValueAnimator.ofFloat(0f, 1f).apply {
            duration = ZOOM_ANIM_DURATION_MS
            interpolator = DecelerateInterpolator()
            addUpdateListener { anim ->
                val f = anim.animatedValue as Float
                currentScale = startScale + (targetScale - startScale) * f
                panX = startPanX + (targetPanX - startPanX) * f
                panY = startPanY + (targetPanY - startPanY) * f
                clampPan()
                applyTransform()
            }
            start()
        }
    }

    private fun cancelZoomAnimation() {
        zoomAnimator?.cancel()
        zoomAnimator = null
    }

    private fun maxPanX(scale: Float): Float = (width * (scale - 1f) / 2f).coerceAtLeast(0f)

    private fun maxPanY(scale: Float): Float = (height * (scale - 1f) / 2f).coerceAtLeast(0f)

    private fun clampPan() {
        val maxX = maxPanX(currentScale)
        val maxY = maxPanY(currentScale)
        panX = panX.coerceIn(-maxX, maxX)
        panY = panY.coerceIn(-maxY, maxY)
    }

    private fun applyTransform() {
        val rv = targetRecyclerView ?: return
        if (width > 0 && height > 0) {
            rv.pivotX = width / 2f
            rv.pivotY = height / 2f
        }
        rv.scaleX = currentScale
        rv.scaleY = currentScale
        rv.translationX = panX
        rv.translationY = panY
    }

    private companion object {
        private const val MIN_SCALE = 1.0f
        private const val MAX_SCALE = 3.0f
        private const val DOUBLE_TAP_SCALE = 2.0f
        private const val SNAP_RESET_THRESHOLD = 1.02f
        private const val ZOOM_ANIM_DURATION_MS = 160L
    }
}
