package com.example.deadmap

import android.content.Intent
import android.graphics.Paint
import android.graphics.Path
import android.graphics.Typeface
import android.os.SystemClock
import androidx.car.app.AppManager
import androidx.car.app.CarAppService
import androidx.car.app.CarContext
import androidx.car.app.Screen
import androidx.car.app.Session
import androidx.car.app.SurfaceCallback
import androidx.car.app.SurfaceContainer
import androidx.car.app.model.Action
import androidx.car.app.model.ActionStrip
import androidx.car.app.model.CarIcon
import androidx.car.app.model.Distance
import androidx.car.app.model.Template
import androidx.car.app.navigation.NavigationManager
import androidx.car.app.navigation.NavigationManagerCallback
import androidx.car.app.navigation.model.Maneuver
import androidx.car.app.navigation.model.NavigationTemplate
import androidx.car.app.navigation.model.RoutingInfo
import androidx.car.app.navigation.model.Step
import androidx.car.app.validation.HostValidator
import androidx.core.graphics.drawable.IconCompat
import androidx.lifecycle.DefaultLifecycleObserver
import androidx.lifecycle.LifecycleOwner
import org.osmdroid.util.GeoPoint
import kotlin.math.cos
import kotlin.math.sin

class SteepCarService : CarAppService() {
    // для разработки пускаем любого хоста; для релиза замени на список из Play Store
    override fun createHostValidator() = HostValidator.ALLOW_ALL_HOSTS_VALIDATOR
    override fun onCreateSession(): Session = object : Session() {
        override fun onCreateScreen(intent: Intent): Screen = NavScreen(carContext)
    }
}

class NavScreen(ctx: CarContext) : Screen(ctx) {
    private var surfaceContainer: SurfaceContainer? = null
    private val nm = carContext.getCarService(NavigationManager::class.java)
    private var started = false
    private var lastSig = ""
    private var lastInv = 0L

    private val routeP = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = 0xFF4A90FF.toInt(); style = Paint.Style.STROKE; strokeWidth = 14f
        strokeCap = Paint.Cap.ROUND; strokeJoin = Paint.Join.ROUND
    }
    private val trackP = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = 0x889AA0A6.toInt(); style = Paint.Style.STROKE; strokeWidth = 6f
        strokeCap = Paint.Cap.ROUND; strokeJoin = Paint.Join.ROUND
    }
    private val arrowFill = Paint(Paint.ANTI_ALIAS_FLAG).apply { color = 0xFF4285F4.toInt() }
    private val arrowLine = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = 0xFFFFFFFF.toInt(); style = Paint.Style.STROKE; strokeWidth = 5f; strokeJoin = Paint.Join.ROUND
    }
    private val textP = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = 0xFFFFFFFF.toInt(); textSize = 44f; typeface = Typeface.DEFAULT_BOLD
    }
    private val bigP = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = 0xFFFFFFFF.toInt(); textSize = 96f; typeface = Typeface.DEFAULT_BOLD
    }

    private val listener: () -> Unit = { onState() }

    init {
        nm.setNavigationManagerCallback(object : NavigationManagerCallback {
            override fun onStopNavigation() { NavState.cancelRequest?.invoke() }
            override fun onAutoDriveEnabled() {}
        })
        carContext.getCarService(AppManager::class.java).setSurfaceCallback(object : SurfaceCallback {
            override fun onSurfaceAvailable(c: SurfaceContainer) { surfaceContainer = c; drawMap() }
            override fun onSurfaceDestroyed(c: SurfaceContainer) { surfaceContainer = null }
        })
        lifecycle.addObserver(object : DefaultLifecycleObserver {
            override fun onStart(owner: LifecycleOwner) { NavState.listeners.add(listener) }
            override fun onStop(owner: LifecycleOwner) { NavState.listeners.remove(listener) }
        })
    }

    private fun onState() {
        drawMap()
        val sig = NavState.maneuver + NavState.navigating
        val now = SystemClock.elapsedRealtime()
        if (sig != lastSig || now - lastInv > 1500) { lastSig = sig; lastInv = now; invalidate() }
        if (NavState.navigating && !started) { nm.navigationStarted(); started = true }
        if (!NavState.navigating && started) { nm.navigationEnded(); started = false }
    }

    override fun onGetTemplate(): Template {
        val strip = ActionStrip.Builder().addAction(
            Action.Builder().setTitle("Отмена").setOnClickListener { NavState.cancelRequest?.invoke() }.build()
        ).build()
        val b = NavigationTemplate.Builder().setActionStrip(strip)
        if (NavState.navigating) {
            val t = NavState.maneuver.lowercase()
            val type = when {
                "налево" in t -> Maneuver.TYPE_TURN_NORMAL_LEFT
                "направо" in t -> Maneuver.TYPE_TURN_NORMAL_RIGHT
                "развор" in t -> Maneuver.TYPE_U_TURN_LEFT
                "прибы" in t -> Maneuver.TYPE_DESTINATION
                else -> Maneuver.TYPE_STRAIGHT
            }
            val icon = CarIcon.Builder(IconCompat.createWithResource(carContext, R.drawable.ic_turn)).build()
            val man = Maneuver.Builder(type).setIcon(icon).build()
            val step = Step.Builder(NavState.maneuver.ifBlank { "Продолжайте движение" }).setManeuver(man).build()
            val d = NavState.maneuverDist
            val dist = if (d >= 1000) Distance.create(d / 1000, Distance.UNIT_KILOMETERS)
            else Distance.create(maxOf(10.0, (d / 10).toInt() * 10.0), Distance.UNIT_METERS)
            b.setNavigationInfo(RoutingInfo.Builder().setCurrentStep(step, dist).build())
        }
        return b.build()
    }

    // Упрощённая карта: Google-плитки на экран машины вывести нельзя, рисуем маршрут сами
    private fun drawMap() {
        val sc = surfaceContainer ?: return
        val surf = sc.surface ?: return
        val c = (try { surf.lockCanvas(null) } catch (e: Exception) { null }) ?: return
        try {
            val w = c.width.toFloat(); val h = c.height.toFloat()
            c.drawColor(0xFF1D2433.toInt())
            if (!NavState.hasPos) { c.drawText("Открой SteepRap Map на телефоне", 40f, h / 2, textP); return }
            val ppm = h / 450f; val cx = w / 2; val cy = h * 0.68f
            val hd = Math.toRadians(NavState.heading); val ch = cos(hd); val sh = sin(hd)
            val kx = cos(Math.toRadians(NavState.lat)) * 111320.0
            fun path(pts: List<GeoPoint>): Path {
                val p = Path(); var first = true
                for (q in pts) {
                    val dx = (q.longitude - NavState.lon) * kx; val dy = (q.latitude - NavState.lat) * 110540.0
                    val xr = dx * ch - dy * sh; val yr = dx * sh + dy * ch
                    val px = (cx + xr * ppm).toFloat(); val py = (cy - yr * ppm).toFloat()
                    if (first) { p.moveTo(px, py); first = false } else p.lineTo(px, py)
                }
                return p
            }
            c.drawPath(path(NavState.track), trackP)
            c.drawPath(path(NavState.route), routeP)
            val a = Path().apply {
                moveTo(cx, cy - 34f); lineTo(cx + 24f, cy + 26f); lineTo(cx, cy + 14f); lineTo(cx - 24f, cy + 26f); close()
            }
            c.drawPath(a, arrowFill); c.drawPath(a, arrowLine)
            c.drawText("%.0f".format(NavState.speedKmh), 40f, 110f, bigP)
            c.drawText(NavState.street, 40f, h - 40f, textP)
        } finally {
            surf.unlockCanvasAndPost(c)
        }
    }
}
