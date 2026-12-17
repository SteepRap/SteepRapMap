package com.example.deadmap

import android.Manifest
import android.annotation.SuppressLint
import android.app.AlertDialog
import android.app.DownloadManager
import android.content.BroadcastReceiver
import android.content.Context
import android.content.IntentFilter
import java.io.File
import org.osmdroid.tileprovider.util.SimpleRegisterReceiver
import android.bluetooth.BluetoothDevice
import android.bluetooth.BluetoothManager
import android.content.Intent
import android.content.pm.PackageManager
import android.graphics.Bitmap
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.ColorMatrix
import android.graphics.ColorMatrixColorFilter
import android.graphics.Paint
import android.graphics.Path
import android.graphics.Typeface
import android.graphics.drawable.BitmapDrawable
import android.graphics.drawable.GradientDrawable
import android.hardware.GeomagneticField
import android.hardware.Sensor
import android.hardware.SensorEvent
import android.hardware.SensorEventListener
import android.hardware.SensorManager
import android.location.Location
import android.location.LocationListener
import android.location.LocationManager
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.provider.Settings
import android.speech.tts.TextToSpeech
import android.text.Editable
import android.text.TextWatcher
import android.view.Choreographer
import android.view.Gravity
import android.view.MotionEvent
import android.view.View
import android.view.inputmethod.EditorInfo
import android.view.inputmethod.InputMethodManager
import android.widget.EditText
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.TextView
import android.widget.Toast
import androidx.appcompat.app.AppCompatActivity
import androidx.appcompat.widget.SwitchCompat
import androidx.core.app.ActivityCompat
import androidx.core.content.ContextCompat
import androidx.core.location.LocationManagerCompat
import androidx.core.view.ViewCompat
import androidx.core.view.WindowCompat
import androidx.core.view.WindowInsetsCompat
import com.google.android.material.button.MaterialButton
import com.google.android.material.card.MaterialCardView
import com.google.android.material.floatingactionbutton.FloatingActionButton
import org.json.JSONArray
import org.json.JSONObject
import org.osmdroid.events.MapEventsReceiver
import org.osmdroid.tileprovider.MapTileProviderBasic
import org.osmdroid.tileprovider.cachemanager.CacheManager
import org.osmdroid.tileprovider.tilesource.ITileSource
import org.osmdroid.tileprovider.tilesource.OnlineTileSourceBase
import org.osmdroid.tileprovider.tilesource.TileSourceFactory
import org.osmdroid.tileprovider.tilesource.XYTileSource
import org.osmdroid.util.GeoPoint
import org.osmdroid.util.MapTileIndex
import org.osmdroid.views.MapView
import org.osmdroid.views.overlay.CopyrightOverlay
import org.osmdroid.views.overlay.MapEventsOverlay
import org.osmdroid.views.overlay.Marker
import org.osmdroid.views.overlay.Polygon
import org.osmdroid.views.overlay.Polyline
import org.osmdroid.views.overlay.TilesOverlay
import java.net.HttpURLConnection
import java.net.URL
import java.net.URLEncoder
import java.util.UUID
import java.util.concurrent.Executors
import kotlin.math.abs
import kotlin.math.atan2
import kotlin.math.cos
import kotlin.math.sin
import kotlin.math.sqrt

class MainActivity : AppCompatActivity(), SensorEventListener {

    private lateinit var mapView: MapView
    private lateinit var arrow: Marker
    private lateinit var accCircle: Polygon
    private lateinit var trackLine: Polyline
    private lateinit var routeLine: Polyline
    private var destMarker: Marker? = null
    private val poiMarkers = ArrayList<Marker>()
    private val trackPts = ArrayList<GeoPoint>(512)

    private val netPool = Executors.newFixedThreadPool(2)

    private lateinit var tvSpeed: TextView
    private lateinit var tvInfo: TextView
    private lateinit var tvGps: TextView
    private lateinit var tvObd: TextView
    private lateinit var tvStreet: TextView
    private lateinit var tvMap: TextView
    private lateinit var tvRpm: TextView
    private lateinit var tvTemp: TextView
    private lateinit var dashCard: MaterialCardView
    private lateinit var spdCol: LinearLayout
    private lateinit var obdCol: LinearLayout
    private lateinit var rebBannerCard: MaterialCardView
    private lateinit var tvRebBanner: TextView

    private var srcIdx = -1
    private var activeSrc = 1
    private var satellite = false
    private var labelsOn = true
    private var voiceOn = true
    private var rotateOn = true
    private var nightMode = true
    private var rebRadarOn = true
    private var liteMode = false
    private var labelsOverlay: TilesOverlay? = null
    private lateinit var tvNav: TextView
    private lateinit var navCard: MaterialCardView
    private lateinit var placeCard: MaterialCardView
    private lateinit var tvPlaceTitle: TextView
    private lateinit var tvPlaceSub: TextView
    private lateinit var btnRouteToPlace: MaterialButton
    private var pendingPoint: GeoPoint? = null

    private var showDashWidget = true
    private var showSpeedometer = true
    private var showRpmMeter = true
    private var showTempMeter = true
    private var tempAlertLimit = 105

    private lateinit var searchEt: EditText
    private lateinit var sm: SensorManager
    private lateinit var lm: LocationManager
    private var locStarted = false

    private var hasPos = false
    private var lat = 0.0
    private var lon = 0.0
    private var errM = 500.0
    private var sinSum = 0.0
    private var cosSum = 1.0
    private var sensorHeading = 0.0
    private var headingOffset = 0.0
    private var headingDeg = 0.0
    private var speedScale = 1.0
    @Volatile private var obdKmh = 0.0
    @Volatile private var obdRpm = 0.0
    @Volatile private var obdTemp = 0
    @Volatile private var lastObdMs = 0L
    @Volatile private var obdState = 0
    private var gpsMs = 0L
    private var gpsAcc = 0.0
    private var gpsSpeed = 0.0
    private var distM = 0.0
    private var follow = true
    private var firstFollow = true
    private var lastTick = 0L
    private var obdThread: Thread? = null
    private val ui = Handler(Looper.getMainLooper())

    private var isRebActive = false
    private var lastGpsFixMs = 0L
    private var rebSpoken = false

    private var street = ""
    @Volatile private var geoBusy = false
    private var lastGeoMs = 0L
    private var lastGeoLat = 0.0
    private var lastGeoLon = 0.0

    @Volatile private var poiBusy = false
    private var lastPoiMs = 0L
    private var lastPoiLat = 0.0
    private var lastPoiLon = 0.0
    private val brandIconCache = HashMap<String, BitmapDrawable>()

    private class Step(val text: String, val endLat: Double, val endLon: Double, val pts: List<GeoPoint>,
                       val mType: String = "", val mMod: String = "") {
        var s500 = false; var s200 = false; var sNow = false
    }
    private val steps = ArrayList<Step>()
    private var stepIdx = 0
    private var routePts = ArrayList<GeoPoint>()
    private var destGeo: GeoPoint? = null
    private var offCount = 0
    private var lastRerouteMs = 0L
    @Volatile private var rerouteBusy = false
    private var routeGen = 0
    private var navTick = 0
    private var tts: TextToSpeech? = null
    private var ttsReady = false

    private lateinit var sugBox: LinearLayout
    private lateinit var sugCard: MaterialCardView
    private lateinit var clearBtn: TextView
    private lateinit var catRow: View
    private lateinit var sheet: MaterialCardView
    private lateinit var sheetBody: View
    private lateinit var shortcutsRow: View
    private lateinit var tvHomeSub: TextView
    private lateinit var tvWorkSub: TextView
    private lateinit var bottomCol: LinearLayout
    private lateinit var sheetInner: LinearLayout
    private var insetBottom = 0
    private var sheetExpanded = true
    private var sheetAutoDone = false
    private var resultsMode = false
    private var pendingSlot: String? = null
    private lateinit var rootView: FrameLayout
    private var sugRunnable: Runnable? = null
    private var sugReq = 0
    private var suppressSug = false
    private var shownHeading = 0.0
    private var lastFrameNs = 0L
    private var lastDrawLat = 0.0
    private var lastDrawLon = 0.0
    private var lastCircleErr = -1.0
    private var lastTrackLat = 0.0
    private var lastTrackLon = 0.0
    private var lastInfoStr = ""
    private var lastSpeedStr = ""
    private var lastRpmStr = ""
    private var lastTempStr = ""
    private var lastGpsStr = ""
    private var lastObdStr = ""

    // --- плавная отрисовка
    private var curV = 0.0
    private var dispInit = false
    private var dispLat = 0.0
    private var dispLon = 0.0
    private var drawnLat = 0.0
    private var drawnLon = 0.0
    private var rotating = false
    private var wasFollow = false
    private var lastCircleMs = 0L

    // --- привязка к дорогам
    private class Roads(val n: Int, val aLa: DoubleArray, val aLo: DoubleArray, val bLa: DoubleArray, val bLo: DoubleArray,
                        val segWay: IntArray, val wayLim: IntArray, val wayName: Array<String>)
    @Volatile private var roads: Roads? = null
    @Volatile private var roadBusy = false
    private var lastRoadMs = 0L
    private var lastRoadLat = 0.0
    private var lastRoadLon = 0.0
    private var snapSeg = -1
    private var snapMs = 0L
    private var snapUx = 0.0
    private var snapUy = 1.0

    // --- сенсор (без аллокаций)
    private val rotM = FloatArray(9)
    private val rotM2 = FloatArray(9)
    private val orient = FloatArray(3)
    private val rv4 = FloatArray(4)
    private var decl = 0.0
    private var declMs = 0L

    // --- стиль карты / UI
    private var autoNight = true
    private var mapboxToken = ""
    private var autoZoom = true
    private var lastNightApplied = false
    private var lastNightCheck = 0L
    private lateinit var routeCasing: Polyline
    private lateinit var tvLimit: TextView
    private lateinit var tvNavDist: TextView
    private lateinit var navIcon: ManeuverView
    private var navNextDist = 1e9
    private var lastNavDist = ""
    private var lastNavWhat = ""
    private var curLimit = 0
    private var curRoadName = ""
    private var roadNameFresh = false
    private var lastLimStr = ""
    private var overSpeed = false
    private var dispZoom = 17.0
    private var dispOff = 0.0

    // --- кластеры магазинов
    private class Poi(val name: String, val addr: String, val pt: GeoPoint)
    private val poiData = ArrayList<Poi>()
    private var lastClusterZoom = -1.0
    private var lastRebuildMs = 0L
    private val clusterIcons = HashMap<Int, BitmapDrawable>()

    // ---- наша офлайн-карта Украины (файл хранится в телефоне, рисует приложение) ----
    private var ownMap = false
    private var usingOwn = false
    private fun ownMapFile() = File(getExternalFilesDir("maps"), "ukraine.map")

    private val dlReceiver = object : BroadcastReceiver() {
        override fun onReceive(c: Context?, i: Intent?) {
            val id = i?.getLongExtra(DownloadManager.EXTRA_DOWNLOAD_ID, -1L) ?: -1L
            val prefs = getSharedPreferences("app", MODE_PRIVATE)
            if (id < 0 || id != prefs.getLong("dl_id", -2L)) return
            val dm = getSystemService(DOWNLOAD_SERVICE) as DownloadManager
            val ok = dm.query(DownloadManager.Query().setFilterById(id)).use {
                it.moveToFirst() && it.getInt(it.getColumnIndexOrThrow(DownloadManager.COLUMN_STATUS)) == DownloadManager.STATUS_SUCCESSFUL
            }
            prefs.edit().putBoolean("own_ready", ok).apply()
            Toast.makeText(this@MainActivity,
                if (ok) "Карта Украины скачана. Включи: Стиль карты → Наша карта Украины" else "Скачивание карты не удалось",
                Toast.LENGTH_LONG).show()
        }
    }

    private fun downloadOwnMap() {
        val f = ownMapFile(); f.parentFile?.mkdirs(); if (f.exists()) f.delete()
        val req = DownloadManager.Request(Uri.parse("https://download.mapsforge.org/maps/v5/europe/ukraine.map"))
            .setTitle("Карта Украины").setDescription("SteepRap Map")
            .setNotificationVisibility(DownloadManager.Request.VISIBILITY_VISIBLE_NOTIFY_COMPLETED)
            .setDestinationInExternalFilesDir(this, "maps", "ukraine.map")
            .addRequestHeader("User-Agent", "SteepRapMap/1.0")
        val id = (getSystemService(DOWNLOAD_SERVICE) as DownloadManager).enqueue(req)
        getSharedPreferences("app", MODE_PRIVATE).edit().putLong("dl_id", id).putBoolean("own_ready", false).apply()
        Toast.makeText(this, "Скачивание началось, смотри шторку уведомлений. Лучше по Wi‑Fi.", Toast.LENGTH_LONG).show()
    }

    // Библиотека офлайн-карты вызывается через рефлексию: если строки в build.gradle.kts ещё нет, приложение всё равно соберётся
    private fun useOwnMap(): Boolean = try {
        val srcCls = Class.forName("org.osmdroid.mapsforge.MapsForgeTileSource")
        srcCls.getMethod("createInstance", android.app.Application::class.java).invoke(null, application)
        val src = srcCls.getMethod("createFromFiles", Array<File>::class.java).invoke(null, arrayOf(ownMapFile()))
        val provCls = Class.forName("org.osmdroid.mapsforge.MapsForgeTileProvider")
        val ctor = provCls.constructors.first { it.parameterTypes.size == 3 }
        val prov = ctor.newInstance(SimpleRegisterReceiver(applicationContext), src, null) as org.osmdroid.tileprovider.MapTileProviderBase
        mapView.setTileProvider(prov)
        mapView.setUseDataConnection(false)
        usingOwn = true
        mapView.invalidate()
        true
    } catch (e: ClassNotFoundException) {
        Toast.makeText(this, "Нет библиотеки офлайн-карты. Добавь строку osmdroid-mapsforge в app/build.gradle.kts", Toast.LENGTH_LONG).show()
        false
    } catch (e: Throwable) {
        Toast.makeText(this, "Не удалось открыть офлайн-карту: ${e.cause?.message ?: e.message}", Toast.LENGTH_LONG).show()
        false
    }

    private fun ownMapDialog() {
        val prefs = getSharedPreferences("app", MODE_PRIVATE)
        val f = ownMapFile()
        val ready = f.exists() && prefs.getBoolean("own_ready", false)
        val b = AlertDialog.Builder(this).setTitle("Наша карта Украины (офлайн)")
        if (ready) {
            b.setMessage("Файл карты уже в телефоне: ${f.length() / 1048576} МБ. Работает без интернета и без чужих серверов: дороги и названия рисует само приложение.")
                .setPositiveButton("Включить") { _, _ ->
                    ownMap = true; satellite = false
                    prefs.edit().putBoolean("own", true).putBoolean("sat", false).apply()
                    applySource(); applyNightMode()
                }
                .setNeutralButton("Удалить файл") { _, _ ->
                    f.delete(); ownMap = false
                    prefs.edit().putBoolean("own_ready", false).putBoolean("own", false).apply()
                    applySource(); applyNightMode()
                }
                .setNegativeButton("Закрыть", null)
        } else {
            b.setMessage("Карта всей Украины со всеми дорогами и названиями улиц хранится прямо в телефоне. Файл большой (обычно от 0,5 до 1 ГБ), качается один раз, лучше по Wi‑Fi. Данные OpenStreetMap.")
                .setPositiveButton("Скачать") { _, _ -> downloadOwnMap() }
                .setNegativeButton("Отмена", null)
        }
        b.show()
    }

    private fun dp(v: Int) = (v * resources.displayMetrics.density).toInt()
    private fun norm180(a: Double): Double { var x = a % 360; if (x > 180) x -= 360; if (x < -180) x += 360; return x }
    private fun norm360(a: Double) = ((a % 360) + 360) % 360

    private fun isInUkraine(la: Double, lo: Double): Boolean {
        return la in 44.35..52.38 && lo in 22.13..40.23
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        val am = getSystemService(ACTIVITY_SERVICE) as android.app.ActivityManager
        val mi = android.app.ActivityManager.MemoryInfo()
        am.getMemoryInfo(mi)
        val lowRam = mi.totalMem <= 2_500_000_000L || Runtime.getRuntime().availableProcessors() <= 4

        val prefs = getSharedPreferences("app", MODE_PRIVATE)
        liteMode = prefs.getBoolean("lite_mode", lowRam)

        org.osmdroid.config.Configuration.getInstance().apply {
            load(applicationContext, getSharedPreferences("osm", MODE_PRIVATE))
            userAgentValue = "SteepRapMap/1.0"
            tileFileSystemCacheMaxBytes = if (liteMode) 80L * 1024 * 1024 else 250L * 1024 * 1024
            tileDownloadThreads = if (liteMode) 2 else 4
            cacheMapTileCount = if (liteMode) 12 else 24
        }
        sm = getSystemService(SENSOR_SERVICE) as SensorManager
        lm = getSystemService(LOCATION_SERVICE) as LocationManager
        NavState.cancelRequest = { stopRoute() }
        tts = TextToSpeech(this) { st ->
            if (st == TextToSpeech.SUCCESS) { tts?.language = java.util.Locale("ru"); ttsReady = true }
        }

        srcIdx = prefs.getInt("src", 4).coerceIn(-1, 5)
        satellite = prefs.getBoolean("sat", false)
        ownMap = prefs.getBoolean("own", false)
        ContextCompat.registerReceiver(this, dlReceiver, IntentFilter(DownloadManager.ACTION_DOWNLOAD_COMPLETE), ContextCompat.RECEIVER_EXPORTED)
        labelsOn = prefs.getBoolean("labels", true)
        voiceOn = prefs.getBoolean("voice", true)
        rotateOn = prefs.getBoolean("rotate", true)
        nightMode = prefs.getBoolean("night", true)
        autoNight = prefs.getBoolean("night_auto", true)
        mapboxToken = prefs.getString("mapbox_token", "") ?: ""
        autoZoom = prefs.getBoolean("auto_zoom", true)
        rebRadarOn = prefs.getBoolean("reb_radar", true)

        showDashWidget = prefs.getBoolean("dash_widget", true)
        showSpeedometer = prefs.getBoolean("dash_speed", true)
        showRpmMeter = prefs.getBoolean("dash_rpm", true)
        showTempMeter = prefs.getBoolean("dash_temp", true)
        tempAlertLimit = prefs.getInt("dash_limit", 105)

        mapView = MapView(this).apply {
            setTileSource(tileSources()[if (srcIdx >= 0) srcIdx else 1].second)
            setMultiTouchControls(true)
            isTilesScaledToDpi = !liteMode
            isHorizontalMapRepetitionEnabled = false
            isVerticalMapRepetitionEnabled = false
            controller.setZoom(6.0)
            controller.setCenter(GeoPoint(48.38, 31.16))
        }
        applyNightMode()

        mapView.setOnTouchListener { _, ev ->
            if (ev.action == MotionEvent.ACTION_MOVE && follow) { follow = false; mapView.mapOrientation = 0f; applyRotation() }
            if (ev.action == MotionEvent.ACTION_DOWN && (searchEt.hasFocus() || resultsMode)) {
                clearSearchFocus(); hideSuggestions(); pendingSlot = null
            }
            false
        }
        buildUi()
        setupOverlays()
        applySource()
        updateDashVisibility()

        Toast.makeText(this, "Версия 3.2: панель поиска сверху", Toast.LENGTH_LONG).show()
        lastTick = System.currentTimeMillis()
        tick.run()
    }

    private fun applyNightMode() {
        val night = isNightNow()
        lastNightApplied = night
        if (!usingOwn && !satellite && (srcIdx == 4 || srcIdx == 5)) {
            val want = if (srcIdx == 5) mapboxSource(night) else cartoSource(night)
            if (mapView.tileProvider.tileSource.name() != want.name()) mapView.setTileSource(want)
            if (srcIdx == 4 && night && !liteMode) {
                val m = floatArrayOf(
                    1.4f, 0f, 0f, 0f, -8f,
                    0f, 1.5f, 0f, 0f, -8f,
                    0f, 0f, 1.8f, 0f, -6f,
                    0f, 0f, 0f, 1f, 0f
                )
                mapView.overlayManager.tilesOverlay.setColorFilter(ColorMatrixColorFilter(ColorMatrix(m)))
            } else mapView.overlayManager.tilesOverlay.setColorFilter(null)
        } else if (night) {
            val blueNightMatrix = floatArrayOf(
                -0.85f,  0.00f,  0.00f, 0f, 225f,
                 0.00f, -0.82f,  0.00f, 0f, 232f,
                 0.00f,  0.00f, -0.55f, 0f, 255f,
                 0.00f,  0.00f,  0.00f, 1f,   0f
            )
            mapView.overlayManager.tilesOverlay.setColorFilter(ColorMatrixColorFilter(ColorMatrix(blueNightMatrix)))
        } else {
            mapView.overlayManager.tilesOverlay.setColorFilter(null)
        }
        mapView.invalidate()
    }

    private fun checkAutoNight(now: Long) {
        if (!autoNight || now - lastNightCheck < 60_000L) return
        lastNightCheck = now
        if (isNightNow() != lastNightApplied) applyNightMode()
    }

    private fun isNightNow(): Boolean =
        if (autoNight) isDark(if (hasPos) lat else 48.38, if (hasPos) lon else 31.16, System.currentTimeMillis()) else nightMode

    // Высота солнца над горизонтом (формулы NOAA): ночь, когда солнце ниже -2°
    private fun isDark(la: Double, lo: Double, nowMs: Long): Boolean {
        val cal = java.util.Calendar.getInstance(java.util.TimeZone.getTimeZone("UTC")).apply { timeInMillis = nowMs }
        val doy = cal.get(java.util.Calendar.DAY_OF_YEAR)
        val hrs = cal.get(java.util.Calendar.HOUR_OF_DAY) + cal.get(java.util.Calendar.MINUTE) / 60.0
        val g = 2 * Math.PI / 365.0 * (doy - 1 + (hrs - 12) / 24.0)
        val decl = 0.006918 - 0.399912 * cos(g) + 0.070257 * sin(g) - 0.006758 * cos(2 * g) +
            0.000907 * sin(2 * g) - 0.002697 * cos(3 * g) + 0.00148 * sin(3 * g)
        val eot = 229.18 * (0.000075 + 0.001868 * cos(g) - 0.032077 * sin(g) - 0.014615 * cos(2 * g) - 0.040849 * sin(2 * g))
        val solarMin = hrs * 60 + eot + 4 * lo
        val ha = Math.toRadians(solarMin / 4.0 - 180.0)
        val latR = Math.toRadians(la)
        val elev = Math.asin(sin(latR) * sin(decl) + cos(latR) * cos(decl) * cos(ha))
        return Math.toDegrees(elev) < -2.0
    }

    private fun updateDashVisibility() {
        dashCard.visibility = if (showDashWidget) View.VISIBLE else View.GONE
        spdCol.visibility = if (showSpeedometer) View.VISIBLE else View.GONE
        obdCol.visibility = if (showRpmMeter || showTempMeter) View.VISIBLE else View.GONE
        tvRpm.visibility = if (showRpmMeter) View.VISIBLE else View.GONE
        tvTemp.visibility = if (showTempMeter) View.VISIBLE else View.GONE
    }

    private fun showMapTypeDialog() {
        val items = arrayOf("Красивая (CARTO, день/ночь)", "Google-схема (OSM-DE)", "Спутник Esri", "Спутник + улицы",
            "Топографическая", "Навигатор (Mapbox, нужен ключ)", "Сменить ключ Mapbox…", "Наша карта Украины (офлайн)")
        val cur = when { ownMap -> 7; satellite && labelsOn -> 3; satellite -> 2; srcIdx == 3 -> 4; srcIdx == 1 -> 1; srcIdx == 5 -> 5; else -> 0 }
        AlertDialog.Builder(this).setTitle("Стиль карты").setSingleChoiceItems(items, cur) { d, i ->
            d.dismiss()
            if (i == 6) { askMapboxToken(false); return@setSingleChoiceItems }
            if (i == 7) { ownMapDialog(); return@setSingleChoiceItems }
            if (i == 5 && mapboxToken.isBlank()) { askMapboxToken(true); return@setSingleChoiceItems }
            chooseStyle(i)
        }.show()
    }

    private fun chooseStyle(i: Int) {
        ownMap = false
        when (i) {
            0 -> { satellite = false; srcIdx = 4 }
            1 -> { satellite = false; srcIdx = 1 }
            2 -> { satellite = true; labelsOn = false }
            3 -> { satellite = true; labelsOn = true }
            4 -> { satellite = false; srcIdx = 3 }
            5 -> { satellite = false; srcIdx = 5 }
        }
        getSharedPreferences("app", MODE_PRIVATE).edit()
            .putBoolean("sat", satellite).putBoolean("labels", labelsOn).putInt("src", srcIdx).putBoolean("own", false).apply()
        applySource(); applyNightMode()
    }

    private fun askMapboxToken(thenSelect: Boolean) {
        val et = EditText(this).apply {
            setText(mapboxToken); hint = "pk.eyJ1…"; setSingleLine(); setPadding(dp(20), dp(14), dp(20), dp(14))
        }
        AlertDialog.Builder(this)
            .setTitle("Ключ Mapbox")
            .setMessage("Стиль «Навигатор» работает через бесплатный ключ Mapbox. Зарегистрируйтесь на account.mapbox.com, скопируйте Default public token (начинается с pk.) и вставьте сюда.")
            .setView(et)
            .setPositiveButton("Сохранить") { _, _ ->
                mapboxToken = et.text.toString().trim()
                getSharedPreferences("app", MODE_PRIVATE).edit().putString("mapbox_token", mapboxToken).apply()
                if (thenSelect && mapboxToken.isNotBlank()) chooseStyle(5)
                else if (srcIdx == 5) { applySource(); applyNightMode() }
            }
            .setNegativeButton("Отмена", null)
            .show()
    }

    private fun showSettings() {
        val prefs = getSharedPreferences("app", MODE_PRIVATE)
        val box = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL; setPadding(dp(22), dp(4), dp(22), dp(8)) }
        fun head(t: String) = TextView(this).apply { text = t; textSize = 13f; alpha = .6f; setPadding(0, dp(16), 0, dp(4)) }
        fun sw(label: String, on: Boolean, change: (Boolean) -> Unit) = SwitchCompat(this).apply {
            text = label; isChecked = on; textSize = 15f; setPadding(0, dp(8), 0, dp(8))
            setOnCheckedChangeListener { _, v -> change(v) }
        }
        fun btn(label: String, click: () -> Unit) =
            MaterialButton(this, null, com.google.android.material.R.attr.materialButtonOutlinedStyle).apply {
                text = label; setOnClickListener { click() }
            }

        box.addView(head("ПРОИЗВОДИТЕЛЬНОСТЬ И ТЕМА"))
        box.addView(sw("Экономичный режим (для слабых телефонов)", liteMode) {
            liteMode = it; prefs.edit().putBoolean("lite_mode", it).apply()
            mapView.isTilesScaledToDpi = !it
            Toast.makeText(this, if (it) "Включен легкий режим" else "Стандартный режим", Toast.LENGTH_SHORT).show()
        })
        box.addView(sw("День/ночь автоматически (по закату)", autoNight) {
            autoNight = it; prefs.edit().putBoolean("night_auto", it).apply(); applyNightMode()
        })
        box.addView(sw("Ночной режим вручную", nightMode) {
            nightMode = it; prefs.edit().putBoolean("night", it).apply(); applyNightMode()
        })
        box.addView(sw("Радар РЭБ-аномалий (Защита)", rebRadarOn) {
            rebRadarOn = it; prefs.edit().putBoolean("reb_radar", it).apply()
            if (!it) { isRebActive = false; rebBannerCard.visibility = View.GONE }
        })
        box.addView(sw("Названия улиц на спутнике", labelsOn) {
            labelsOn = it; prefs.edit().putBoolean("labels", it).apply(); if (satellite) setLabels(it)
        })

        box.addView(head("БОРТОВОЙ КОМПЬЮТЕР И ПРИБОРЫ"))
        box.addView(sw("Показывать панель приборов", showDashWidget) {
            showDashWidget = it; prefs.edit().putBoolean("dash_widget", it).apply(); updateDashVisibility()
        })
        box.addView(sw("Отображать скорость (км/ч)", showSpeedometer) {
            showSpeedometer = it; prefs.edit().putBoolean("dash_speed", it).apply(); updateDashVisibility()
        })
        box.addView(sw("Отображать обороты (RPM)", showRpmMeter) {
            showRpmMeter = it; prefs.edit().putBoolean("dash_rpm", it).apply(); updateDashVisibility()
        })
        box.addView(sw("Отображать температуру мотора", showTempMeter) {
            showTempMeter = it; prefs.edit().putBoolean("dash_temp", it).apply(); updateDashVisibility()
        })

        box.addView(head("НАВИГАЦИЯ"))
        box.addView(sw("Голосовые подсказки", voiceOn) { voiceOn = it; prefs.edit().putBoolean("voice", it).apply() })
        box.addView(sw("Авто-масштаб по скорости", autoZoom) {
            autoZoom = it; prefs.edit().putBoolean("auto_zoom", it).apply()
        })
        box.addView(sw("Поворачивать карту по курсу", rotateOn) {
            rotateOn = it; prefs.edit().putBoolean("rotate", it).apply(); applyRotation()
        })

        box.addView(head("ОБСЛУЖИВАНИЕ"))
        box.addView(btn("Сбросить калибровку курса и скорости") {
            headingOffset = 0.0; speedScale = 1.0; Toast.makeText(this, "Сброшено", Toast.LENGTH_SHORT).show()
        })
        box.addView(btn("Очистить кэш карты") {
            mapView.tileProvider.clearTileCache(); Toast.makeText(this, "Кэш очищен", Toast.LENGTH_SHORT).show()
        })

        AlertDialog.Builder(this).setTitle("Настройки").setView(ScrollView(this).apply { addView(box) })
            .setPositiveButton("Готово", null).show()
    }

    private fun tileSources(): List<Pair<String, ITileSource>> = listOf(
        "OSM" to TileSourceFactory.MAPNIK,
        "Google-стиль" to object : XYTileSource("OsmDe", 0, 19, 256, ".png", arrayOf("https://tile.openstreetmap.de/")) {
            override fun getCopyrightNotice(): String = "© OpenStreetMap contributors"
        },
        "Esri" to object : XYTileSource("EsriStreet", 0, 19, 256, "", arrayOf("https://server.arcgisonline.com/")) {
            override fun getTileURLString(pMapTileIndex: Long): String =
                "https://server.arcgisonline.com/ArcGIS/rest/services/World_Street_Map/MapServer/tile/" +
                    MapTileIndex.getZoom(pMapTileIndex) + "/" + MapTileIndex.getY(pMapTileIndex) + "/" + MapTileIndex.getX(pMapTileIndex)
            override fun getCopyrightNotice(): String = "© Esri"
        },
        "Topo" to object : XYTileSource("OpenTopoMap", 0, 17, 256, ".png", arrayOf(
            "https://a.tile.opentopomap.org/", "https://b.tile.opentopomap.org/", "https://c.tile.opentopomap.org/")) {
            override fun getCopyrightNotice(): String = "© OpenStreetMap contributors"
        },
        "CARTO" to cartoSource(isNightNow()),
        "Mapbox" to mapboxSource(isNightNow())
    )

    // Стиль «как в навигаторах»: Mapbox Navigation Day/Night (нужен бесплатный ключ). Без ключа — CARTO.
    private fun mapboxSource(dark: Boolean): ITileSource {
        if (mapboxToken.isBlank()) return cartoSource(dark)
        val style = if (dark) "navigation-night-v1" else "navigation-day-v1"
        return object : XYTileSource(if (dark) "MapboxNavNight" else "MapboxNavDay", 0, 20, 256,
            "@2x?access_token=$mapboxToken",
            arrayOf("https://api.mapbox.com/styles/v1/mapbox/$style/tiles/256/")) {
            override fun getCopyrightNotice(): String = "© Mapbox © OpenStreetMap contributors"
        }
    }

    private fun cartoSource(dark: Boolean): ITileSource {
        val path = if (dark) "dark_all/" else "rastertiles/voyager/"
        return object : XYTileSource(if (dark) "CartoDark" else "CartoVoyager", 0, 19, 256, ".png", arrayOf(
            "https://a.basemaps.cartocdn.com/$path", "https://b.basemaps.cartocdn.com/$path", "https://c.basemaps.cartocdn.com/$path")) {
            override fun getCopyrightNotice(): String = "© OpenStreetMap contributors © CARTO"
        }
    }

    private fun setActive() {
        val t = tileSources()[activeSrc]
        mapView.setTileSource(t.second)
        tvMap.text = if (srcIdx < 0) "Карта: Авто" else "Карта: ${t.first}"
        mapView.invalidate()
    }

    private fun satSource(): ITileSource = object : XYTileSource("EsriImagery", 0, 19, 256, "", arrayOf("https://server.arcgisonline.com/")) {
        override fun getTileURLString(pMapTileIndex: Long): String =
            "https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/" +
                MapTileIndex.getZoom(pMapTileIndex) + "/" + MapTileIndex.getY(pMapTileIndex) + "/" + MapTileIndex.getX(pMapTileIndex)
    }

    private fun setLabels(on: Boolean) {
        labelsOverlay?.let { mapView.overlays.remove(it) }
        labelsOverlay = null
        if (on) {
            val src = object : XYTileSource("EsriRoads", 0, 19, 256, "", arrayOf("https://server.arcgisonline.com/")) {
                override fun getTileURLString(pMapTileIndex: Long): String =
                    "https://server.arcgisonline.com/ArcGIS/rest/services/Reference/World_Transportation/MapServer/tile/" +
                        MapTileIndex.getZoom(pMapTileIndex) + "/" + MapTileIndex.getY(pMapTileIndex) + "/" + MapTileIndex.getX(pMapTileIndex)
            }
            val ov = TilesOverlay(MapTileProviderBasic(applicationContext, src), this)
            ov.loadingBackgroundColor = Color.TRANSPARENT; ov.loadingLineColor = Color.TRANSPARENT
            labelsOverlay = ov; mapView.overlays.add(0, ov)
        }
        mapView.invalidate()
    }

    private fun applySource() {
        if (ownMap && !satellite && ownMapFile().exists()) {
            setLabels(false)
            if (usingOwn || useOwnMap()) { tvMap.text = "Карта: Наша (офлайн)"; return }
        }
        if (usingOwn) {        // вернуться к обычному провайдеру плиток
            mapView.setTileProvider(MapTileProviderBasic(applicationContext))
            mapView.setUseDataConnection(true)
            usingOwn = false
        }
        if (satellite) { mapView.setTileSource(satSource()); tvMap.text = "Карта: Спутник"; setLabels(labelsOn); return }
        setLabels(false)
        if (srcIdx >= 0) { activeSrc = srcIdx; setActive(); return }
        tvMap.text = "Карта: проверка…"
        netPool.execute {
            val list = tileSources()
            var found = -1
            for (i in listOf(1, 2, 3, 0)) { if (probe(list[i].second)) { found = i; break } }
            runOnUiThread {
                if (srcIdx != -1) return@runOnUiThread
                if (found >= 0) { activeSrc = found; setActive() } else { activeSrc = 1; setActive() }
            }
        }
    }

    private fun probe(src: ITileSource): Boolean = try {
        val u = (src as OnlineTileSourceBase).getTileURLString(MapTileIndex.getTileIndex(6, 36, 20))
        val c = URL(u).openConnection() as HttpURLConnection
        c.setRequestProperty("User-Agent", "SteepRapMap/1.0")
        c.connectTimeout = 3500; c.readTimeout = 3500
        val ok = c.responseCode == 200 && (c.contentType ?: "").startsWith("image")
        c.disconnect(); ok
    } catch (e: Exception) { false }

    private fun chip() = TextView(this).apply {
        textSize = 12f; setTypeface(typeface, Typeface.BOLD)
        setPadding(dp(12), dp(6), dp(12), dp(6))
        background = GradientDrawable().apply { cornerRadius = dp(16).toFloat(); setColor(0xF21E293B.toInt()) }
        setTextColor(Color.WHITE)
        elevation = if (liteMode) 0f else dp(3).toFloat()
    }

    private fun buildUi() {
        WindowCompat.setDecorFitsSystemWindows(window, false)
        window.statusBarColor = Color.TRANSPARENT
        window.setSoftInputMode(android.view.WindowManager.LayoutParams.SOFT_INPUT_ADJUST_RESIZE)

        val root = FrameLayout(this)
        rootView = root
        root.isFocusableInTouchMode = true
        root.addView(mapView, FrameLayout.LayoutParams(-1, -1))

        searchEt = EditText(this).apply {
            hint = "Куда едем?"
            setHintTextColor(0x99FFFFFF.toInt())
            setTextColor(Color.WHITE)
            setSingleLine(); background = null; textSize = 17f
            imeOptions = EditorInfo.IME_ACTION_SEARCH
            setPadding(dp(6), dp(15), dp(8), dp(15))
            isCursorVisible = false
            setOnEditorActionListener { _, id, _ ->
                if (id == EditorInfo.IME_ACTION_SEARCH) { search(text.toString()); true } else false
            }
            setOnFocusChangeListener { _, f ->
                isCursorVisible = f
                if (f) { setSheetExpanded(true); if (text.isNullOrEmpty()) showRecents() }
            }
            setOnClickListener { setSheetExpanded(true); if (text.isNullOrEmpty()) showRecents() }
        }
        val pillBg = 0xFF2A2E45.toInt()
        val lens = TextView(this).apply { text = "🔍"; textSize = 18f; alpha = .85f; setPadding(dp(18), 0, dp(6), 0) }
        clearBtn = TextView(this).apply {
            text = "✕"; textSize = 17f; setTextColor(Color.WHITE); alpha = .8f; visibility = View.GONE
            setPadding(dp(10), dp(8), dp(14), dp(8)); contentDescription = "Очистить"
            setOnClickListener {
                searchEt.setText(""); searchEt.requestFocus()
                (getSystemService(INPUT_METHOD_SERVICE) as InputMethodManager).showSoftInput(searchEt, 0)
            }
        }
        val pill = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL; gravity = Gravity.CENTER_VERTICAL
            background = GradientDrawable().apply { cornerRadius = dp(28).toFloat(); setColor(pillBg) }
            addView(lens)
            addView(searchEt, LinearLayout.LayoutParams(0, -2, 1f))
            addView(clearBtn)
        }
        val gearBtn = TextView(this).apply {
            text = "⚙"; textSize = 22f; gravity = Gravity.CENTER; contentDescription = "Настройки"
            setTextColor(Color.WHITE)
            background = GradientDrawable().apply { shape = GradientDrawable.OVAL; setColor(pillBg) }
            setOnClickListener { showSettings() }
        }
        val searchLine = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL; gravity = Gravity.CENTER_VERTICAL
            addView(pill, LinearLayout.LayoutParams(0, dp(54), 1f))
            addView(gearBtn, LinearLayout.LayoutParams(dp(54), dp(54)).apply { leftMargin = dp(10) })
        }
        val cardElev = if (liteMode) 0f else dp(6).toFloat()
        tvGps = chip(); tvObd = chip()
        tvMap = chip().apply {
            text = "Ночной стиль"; setTextColor(0xFF60A5FA.toInt())
            setOnClickListener { showMapTypeDialog() }
        }
        val chips = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            addView(tvGps); addView(tvObd, LinearLayout.LayoutParams(-2, -2).apply { leftMargin = dp(8) })
            addView(tvMap, LinearLayout.LayoutParams(-2, -2).apply { leftMargin = dp(8) })
        }
        navIcon = ManeuverView(this)
        tvNavDist = TextView(this).apply { textSize = 26f; setTypeface(typeface, Typeface.BOLD); setTextColor(Color.WHITE) }
        tvNav = TextView(this).apply { textSize = 14f; alpha = .85f; maxLines = 2; setTextColor(Color.WHITE) }
        val navCol = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL; addView(tvNavDist); addView(tvNav) }
        val navRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL; gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(14), dp(10), dp(18), dp(10))
            addView(navIcon, LinearLayout.LayoutParams(dp(56), dp(56)))
            addView(navCol, LinearLayout.LayoutParams(0, -2, 1f).apply { leftMargin = dp(14) })
        }
        navCard = MaterialCardView(this).apply {
            radius = dp(20).toFloat(); cardElevation = cardElev; visibility = View.GONE
            setCardBackgroundColor(0xEE1E293B.toInt())
            addView(navRow); setOnClickListener { stopRoute() }
        }

        tvRebBanner = TextView(this).apply {
            text = "🛡️ ВНИМАНИЕ: ЗОНА РЭБ / СБОЙ GPS. ИДЕМ ПО ПРИБОРАМ"
            textSize = 13f; setTypeface(typeface, Typeface.BOLD); setTextColor(Color.WHITE)
            setPadding(dp(16), dp(10), dp(16), dp(10)); gravity = Gravity.CENTER
        }
        rebBannerCard = MaterialCardView(this).apply {
            radius = dp(16).toFloat(); cardElevation = cardElev
            setCardBackgroundColor(0xFFD93025.toInt()); visibility = View.GONE
            addView(tvRebBanner)
        }

        tvPlaceTitle = TextView(this).apply { textSize = 16f; setTypeface(typeface, Typeface.BOLD); maxLines = 1; setTextColor(Color.WHITE) }
        tvPlaceSub = TextView(this).apply { textSize = 13f; alpha = .7f; maxLines = 1; setTextColor(Color.WHITE) }
        btnRouteToPlace = MaterialButton(this).apply {
            text = "Маршрут"; setBackgroundColor(0xFF2563EB.toInt()); setTextColor(Color.WHITE)
            setOnClickListener { pendingPoint?.let { startRoute(it); placeCard.visibility = View.GONE } }
        }
        val btnHere = MaterialButton(this).apply {
            text = "Я здесь"; setBackgroundColor(0xFF334155.toInt()); setTextColor(Color.WHITE)
            setOnClickListener { pendingPoint?.let { setStart(it) }; closePlaceCard() }
        }
        val closeBtn = TextView(this).apply {
            text = "✕"; textSize = 20f; setTextColor(Color.WHITE); alpha = .8f
            setPadding(dp(14), dp(4), dp(2), dp(8)); contentDescription = "Закрыть"
            setOnClickListener { closePlaceCard() }
        }
        val titleRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL; gravity = Gravity.CENTER_VERTICAL
            addView(tvPlaceTitle, LinearLayout.LayoutParams(0, -2, 1f)); addView(closeBtn)
        }
        val btnRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            addView(btnRouteToPlace, LinearLayout.LayoutParams(0, -2, 1f))
            addView(btnHere, LinearLayout.LayoutParams(-2, -2).apply { leftMargin = dp(8) })
        }
        val placeLayout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL; setPadding(dp(16), dp(14), dp(16), dp(14))
            addView(titleRow); addView(tvPlaceSub, LinearLayout.LayoutParams(-1, -2).apply { setMargins(0, dp(2), 0, dp(10)) })
            addView(btnRow, LinearLayout.LayoutParams(-1, -2))
        }
        placeCard = MaterialCardView(this).apply {
            radius = dp(16).toFloat(); cardElevation = cardElev; visibility = View.GONE
            setCardBackgroundColor(0xEE1E293B.toInt())
            addView(placeLayout)
        }

        sugBox = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL }
        sugCard = MaterialCardView(this).apply {
            radius = 0f; cardElevation = 0f; visibility = View.GONE
            setCardBackgroundColor(Color.TRANSPARENT)
            addView(object : ScrollView(this@MainActivity) {
                override fun onMeasure(w: Int, h: Int) {
                    super.onMeasure(w, View.MeasureSpec.makeMeasureSpec((resources.displayMetrics.heightPixels * 0.34).toInt(), View.MeasureSpec.AT_MOST))
                }
            }.apply { isVerticalScrollBarEnabled = false; addView(sugBox) })
        }
        searchEt.addTextChangedListener(object : TextWatcher {
            override fun afterTextChanged(e: Editable?) {
                clearBtn.visibility = if (e.isNullOrEmpty()) View.GONE else View.VISIBLE
                onQueryChanged(e?.toString() ?: "")
            }
            override fun beforeTextChanged(s: CharSequence?, st: Int, c: Int, a: Int) {}
            override fun onTextChanged(s: CharSequence?, st: Int, b: Int, c: Int) {}
        })

        val catDefs = listOf("🛒" to "Продукты", "⛽" to "АЗС", "💊" to "Аптека", "☕" to "Кафе", "🏧" to "Банкомат", "🅿️" to "Парковка", "🍽️" to "Ресторан")
        val catLine = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL; setPadding(0, 0, 0, 0) }
        for ((ic, lb) in catDefs) {
            catLine.addView(TextView(this).apply {
                text = "$ic  $lb"; textSize = 13f; setTextColor(Color.WHITE)
                setPadding(dp(14), dp(8), dp(14), dp(8))
                background = GradientDrawable().apply { cornerRadius = dp(18).toFloat(); setColor(0xEE1E293B.toInt()) }
                setOnClickListener { quickSearch(lb) }
            }, LinearLayout.LayoutParams(-2, -2).apply { rightMargin = dp(8) })
        }
        catRow = android.widget.HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false; addView(catLine) }

        // ---- нижняя панель: поиск, Дом/Работа, недавние ----
        tvHomeSub = TextView(this); tvWorkSub = TextView(this)
        fun shortCard(icon: String, label: String, subTv: TextView, slot: String): MaterialCardView {
            val ic = TextView(this).apply {
                text = icon; textSize = 18f; gravity = Gravity.CENTER
                background = GradientDrawable().apply { shape = GradientDrawable.OVAL; setColor(0x332563EB) }
            }
            val tl = TextView(this).apply { text = label; textSize = 17f; setTypeface(typeface, Typeface.BOLD); setTextColor(Color.WHITE) }
            subTv.apply {
                textSize = 12f; alpha = .65f; maxLines = 1
                ellipsize = android.text.TextUtils.TruncateAt.END; setTextColor(Color.WHITE)
            }
            val col = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL; addView(tl); addView(subTv) }
            val row = LinearLayout(this).apply {
                orientation = LinearLayout.HORIZONTAL; gravity = Gravity.CENTER_VERTICAL
                setPadding(dp(12), dp(12), dp(12), dp(12))
                addView(ic, LinearLayout.LayoutParams(dp(40), dp(40)))
                addView(col, LinearLayout.LayoutParams(0, -2, 1f).apply { leftMargin = dp(10) })
            }
            return MaterialCardView(this).apply {
                radius = dp(20).toFloat(); cardElevation = 0f; setCardBackgroundColor(pillBg)
                addView(row)
                setOnClickListener { onSlotClick(slot) }
                setOnLongClickListener { editSlot(slot); true }
            }
        }
        shortcutsRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            addView(shortCard("🏠", "Дом", tvHomeSub, "home"), LinearLayout.LayoutParams(0, -2, 1f).apply { rightMargin = dp(5) })
            addView(shortCard("💼", "Работа", tvWorkSub, "work"), LinearLayout.LayoutParams(0, -2, 1f).apply { leftMargin = dp(5) })
        }
        val handleBar = View(this).apply { background = GradientDrawable().apply { cornerRadius = dp(2).toFloat(); setColor(0x66FFFFFF) } }
        val handleBox = FrameLayout(this).apply {
            addView(handleBar, FrameLayout.LayoutParams(dp(44), dp(4), Gravity.CENTER))
            var y0 = 0f
            setOnTouchListener { _, ev ->
                when (ev.actionMasked) {
                    MotionEvent.ACTION_DOWN -> y0 = ev.rawY
                    MotionEvent.ACTION_UP -> {
                        val dy = ev.rawY - y0
                        if (dy > dp(24)) setSheetExpanded(true)          // тянем вниз: раскрыть
                        else if (dy < -dp(24)) setSheetExpanded(false)
                        else setSheetExpanded(!sheetExpanded)
                    }
                }
                true
            }
        }
        val bodyLay = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            addView(shortcutsRow, LinearLayout.LayoutParams(-1, -2).apply { topMargin = dp(14) })
            addView(catRow, LinearLayout.LayoutParams(-1, -2).apply { topMargin = dp(10) })
            addView(sugCard, LinearLayout.LayoutParams(-1, -2).apply { topMargin = dp(6) })
        }
        sheetBody = bodyLay
        sheetInner = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            addView(searchLine, LinearLayout.LayoutParams(-1, -2).apply { topMargin = dp(10) })
            addView(bodyLay)
            addView(handleBox, LinearLayout.LayoutParams(-1, dp(26)))
        }
        sheet = MaterialCardView(this).apply {
            radius = dp(28).toFloat(); cardElevation = dp(10).toFloat()
            setCardBackgroundColor(0xFF1A1C2B.toInt())
            addView(sheetInner)
        }

        val top = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            addView(sheet, LinearLayout.LayoutParams(-1, -2).apply { setMargins(dp(10), dp(6), dp(10), 0) })
            addView(chips, LinearLayout.LayoutParams(-2, -2).apply { setMargins(dp(20), dp(8), 0, 0) })
            addView(navCard, LinearLayout.LayoutParams(-1, -2).apply { setMargins(dp(16), dp(10), dp(16), 0) })
        }
        root.addView(top, FrameLayout.LayoutParams(-1, -2, Gravity.TOP))

        tvSpeed = TextView(this).apply { textSize = 38f; setTypeface(typeface, Typeface.BOLD); text = "0"; setTextColor(0xFF60A5FA.toInt()) }
        val speedUnit = TextView(this).apply { text = "км/ч"; textSize = 11f; alpha = .7f; setTextColor(Color.WHITE) }
        spdCol = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL; gravity = Gravity.CENTER; addView(tvSpeed); addView(speedUnit) }

        tvRpm = TextView(this).apply { text = "RPM: 0"; textSize = 11f; setTypeface(typeface, Typeface.BOLD); setTextColor(Color.WHITE) }
        tvTemp = TextView(this).apply { text = "Temp: --°C"; textSize = 11f; setTypeface(typeface, Typeface.BOLD); setTextColor(Color.WHITE) }
        obdCol = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL; gravity = Gravity.START; setPadding(dp(6), 0, 0, 0)
            addView(tvRpm); addView(tvTemp, LinearLayout.LayoutParams(-2, -2).apply { topMargin = dp(4) })
        }

        tvLimit = TextView(this).apply {
            textSize = 15f; setTypeface(typeface, Typeface.BOLD); setTextColor(Color.BLACK); gravity = Gravity.CENTER
            visibility = View.GONE
            background = GradientDrawable().apply { shape = GradientDrawable.OVAL; setColor(Color.WHITE); setStroke(dp(4), 0xFFD93025.toInt()) }
        }
        val dashLayout = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL; gravity = Gravity.CENTER_VERTICAL; setPadding(dp(10), dp(6), dp(12), dp(6))
            addView(spdCol)
            addView(tvLimit, LinearLayout.LayoutParams(dp(44), dp(44)).apply { leftMargin = dp(8) }); addView(obdCol, LinearLayout.LayoutParams(-2, -2).apply { leftMargin = dp(10) })
        }
        dashCard = MaterialCardView(this).apply {
            radius = dp(20).toFloat(); cardElevation = cardElev
            setCardBackgroundColor(0xEE0F172A.toInt())
            addView(dashLayout)
        }

        tvInfo = TextView(this).apply { textSize = 12f; alpha = .75f; setTextColor(Color.WHITE) }
        tvStreet = TextView(this).apply {
            textSize = 14f; setTypeface(typeface, Typeface.BOLD); maxLines = 1
            ellipsize = android.text.TextUtils.TruncateAt.END; setTextColor(Color.WHITE)
        }
        val left = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL; addView(tvStreet); addView(tvInfo)
        }
        val obdBtn = MaterialButton(this).apply { text = "OBD"; setBackgroundColor(0xFF2563EB.toInt()); setTextColor(Color.WHITE); setOnClickListener { pickDevice() } }
        val offBtn = MaterialButton(this).apply { text = "Офлайн"; setBackgroundColor(0xFF334155.toInt()); setTextColor(Color.WHITE); setOnClickListener { downloadArea() } }
        val btns = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL; addView(obdBtn); addView(offBtn) }

        val panelRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL; gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(14), dp(8), dp(12), dp(10))
            addView(dashCard, LinearLayout.LayoutParams(-2, -2).apply { rightMargin = dp(10) })
            addView(left, LinearLayout.LayoutParams(0, -2, 1f)); addView(btns)
        }
        val panel = MaterialCardView(this).apply {
            radius = dp(24).toFloat(); cardElevation = cardElev
            setCardBackgroundColor(0xEE1E293B.toInt())
            addView(panelRow)
        }
        val fab = FloatingActionButton(this).apply {
            setImageResource(android.R.drawable.ic_menu_mylocation)
            setOnClickListener { follow = true; firstFollow = true; applyRotation(); updateMap() }
        }
        val mapFab = FloatingActionButton(this).apply {
            setImageResource(android.R.drawable.ic_menu_mapmode)
            contentDescription = "Вид карты"; size = FloatingActionButton.SIZE_MINI
            setOnClickListener { showMapTypeDialog() }
        }
        val bottom = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            addView(placeCard, LinearLayout.LayoutParams(-1, -2).apply { setMargins(dp(12), 0, dp(12), dp(8)) })
            addView(mapFab, LinearLayout.LayoutParams(-2, -2).apply { gravity = Gravity.END; setMargins(0, 0, dp(24), dp(10)) })
            addView(fab, LinearLayout.LayoutParams(-2, -2).apply { gravity = Gravity.END; setMargins(0, 0, dp(16), dp(12)) })
            addView(rebBannerCard, LinearLayout.LayoutParams(-1, -2).apply { setMargins(dp(12), 0, dp(12), dp(8)) })
            addView(panel, LinearLayout.LayoutParams(-1, -2).apply { setMargins(dp(12), 0, dp(12), dp(10)) })
        }
        bottomCol = bottom
        root.addView(bottom, FrameLayout.LayoutParams(-1, -2, Gravity.BOTTOM))

        ViewCompat.setOnApplyWindowInsetsListener(root) { _, insets ->
            val s = insets.getInsets(WindowInsetsCompat.Type.systemBars())
            val imeB = if (android.os.Build.VERSION.SDK_INT >= 30) insets.getInsets(WindowInsetsCompat.Type.ime()).bottom else 0
            top.setPadding(0, s.top, 0, 0)
            insetBottom = s.bottom
            applyBottomInset()
            insets
        }
        refreshShortcuts()
        renderIdle()
        setSheetExpanded(resources.displayMetrics.heightPixels / resources.displayMetrics.density >= 720f)
        setContentView(root)
        root.requestFocus()
    }

    private fun arrowBitmap(): BitmapDrawable {
        val sz = dp(if (liteMode) 52 else 76)
        val bmp = Bitmap.createBitmap(sz, sz, Bitmap.Config.ARGB_8888)
        val c = Canvas(bmp)
        val cx = sz / 2f
        val cy = sz / 2f
        if (!liteMode) {
            val r = sz * 0.5f
            val cone = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                shader = android.graphics.RadialGradient(cx, cy, r, intArrayOf(0x663B82F6, 0x003B82F6),
                    floatArrayOf(0.15f, 1f), android.graphics.Shader.TileMode.CLAMP)
            }
            c.drawArc(android.graphics.RectF(cx - r, cy - r, cx + r, cy + r), -128f, 76f, true, cone)
        }
        val path = Path().apply {
            moveTo(cx, sz * 0.24f); lineTo(cx + sz * 0.2f, sz * 0.74f)
            lineTo(cx, sz * 0.62f); lineTo(cx - sz * 0.2f, sz * 0.74f); close()
        }
        c.drawPath(path, Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = 0xFF2563EB.toInt(); setShadowLayer(dp(5).toFloat(), 0f, dp(2).toFloat(), 0x99000000.toInt())
        })
        c.drawPath(path, Paint(Paint.ANTI_ALIAS_FLAG).apply {
            shader = android.graphics.LinearGradient(cx, sz * 0.24f, cx, sz * 0.74f, 0xFF7DB8FF.toInt(), 0xFF1D5FE0.toInt(),
                android.graphics.Shader.TileMode.CLAMP)
        })
        c.drawPath(path, Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE; color = Color.WHITE; strokeWidth = dp(2).toFloat(); strokeJoin = Paint.Join.ROUND
        })
        return BitmapDrawable(resources, bmp)
    }

    private fun turnAngle(mod: String) = when (mod) {
        "left" -> -90.0; "right" -> 90.0; "slight left" -> -45.0; "slight right" -> 45.0
        "sharp left" -> -135.0; "sharp right" -> 135.0; "uturn" -> 180.0; else -> 0.0
    }

    // Крупная стрелка манёвра на карточке навигации
    private inner class ManeuverView(ctx: android.content.Context) : View(ctx) {
        private var mType = ""
        private var mMod = ""
        private val stroke = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE; style = Paint.Style.STROKE; strokeCap = Paint.Cap.ROUND; strokeJoin = Paint.Join.ROUND
        }
        private val fill = Paint(Paint.ANTI_ALIAS_FLAG).apply { color = Color.WHITE; style = Paint.Style.FILL }
        private val path = Path()

        fun set(type: String, mod: String) {
            if (type != mType || mod != mMod) { mType = type; mMod = mod; invalidate() }
        }

        private fun head(c: Canvas, ex: Float, ey: Float, th: Double, h: Float) {
            val dx = sin(th).toFloat(); val dy = -cos(th).toFloat()
            val px = cos(th).toFloat(); val py = sin(th).toFloat()
            path.reset()
            path.moveTo(ex + dx * h * 0.17f, ey + dy * h * 0.17f)
            path.lineTo(ex + px * h * 0.15f, ey + py * h * 0.15f)
            path.lineTo(ex - px * h * 0.15f, ey - py * h * 0.15f)
            path.close()
            c.drawPath(path, fill)
        }

        override fun onDraw(c: Canvas) {
            val w = width.toFloat(); val h = height.toFloat()
            if (w < 2f) return
            val cx = w / 2f
            stroke.strokeWidth = h * 0.11f
            when {
                mType == "arrive" -> {
                    c.drawCircle(cx, h * 0.45f, h * 0.2f, stroke)
                    c.drawCircle(cx, h * 0.45f, h * 0.07f, fill)
                }
                mType == "roundabout" || mType == "rotary" -> {
                    val r = h * 0.2f; val cy = h * 0.5f
                    c.drawCircle(cx, cy, r, stroke)
                    c.drawLine(cx, h * 0.95f, cx, cy + r, stroke)
                    val th = Math.toRadians(turnAngle(mMod))
                    val sx = cx + r * sin(th).toFloat(); val sy = cy - r * cos(th).toFloat()
                    val ex = sx + h * 0.2f * sin(th).toFloat(); val ey = sy - h * 0.2f * cos(th).toFloat()
                    c.drawLine(sx, sy, ex, ey, stroke)
                    head(c, ex, ey, th, h)
                }
                mMod == "uturn" -> {
                    path.reset()
                    path.moveTo(cx - h * 0.2f, h * 0.92f); path.lineTo(cx - h * 0.2f, h * 0.34f)
                    path.cubicTo(cx - h * 0.2f, h * 0.04f, cx + h * 0.2f, h * 0.04f, cx + h * 0.2f, h * 0.34f)
                    path.lineTo(cx + h * 0.2f, h * 0.56f)
                    c.drawPath(path, stroke)
                    head(c, cx + h * 0.2f, h * 0.56f, Math.PI, h)
                }
                else -> {
                    val th = Math.toRadians(turnAngle(mMod))
                    val cy = h * 0.55f; val rr = h * 0.3f
                    val ex = cx + rr * sin(th).toFloat(); val ey = cy - rr * cos(th).toFloat()
                    path.reset()
                    path.moveTo(cx, h * 0.92f); path.lineTo(cx, cy); path.lineTo(ex, ey)
                    c.drawPath(path, stroke)
                    head(c, ex, ey, th, h)
                }
            }
        }
    }

    // Белые стрелочки направления вдоль линии маршрута
    private inner class RouteArrows : org.osmdroid.views.overlay.Overlay() {
        private val paint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE; style = Paint.Style.STROKE; strokeWidth = dp(2).toFloat()
            strokeCap = Paint.Cap.ROUND; strokeJoin = Paint.Join.ROUND
        }
        private val chevron = Path()
        private val a = android.graphics.Point()
        private val b = android.graphics.Point()

        override fun draw(c: Canvas, osmv: MapView, shadow: Boolean) {
            if (shadow || liteMode) return
            val pts = routePts
            if (pts.size < 2) return
            if (chevron.isEmpty) {
                val sz = dp(4).toFloat()
                chevron.moveTo(-sz, -sz); chevron.lineTo(0f, 0f); chevron.lineTo(-sz, sz)
            }
            val proj = osmv.projection
            val spacing = dp(64).toFloat()
            var next = spacing / 2f
            proj.toPixels(pts[0], a)
            val n = minOf(pts.size, 300)
            for (i in 1 until n) {
                proj.toPixels(pts[i], b)
                val dx = (b.x - a.x).toFloat(); val dy = (b.y - a.y).toFloat()
                val len = sqrt(dx * dx + dy * dy)
                if (len > 0.5f) {
                    var pos = next
                    val ang = Math.toDegrees(atan2(dy.toDouble(), dx.toDouble())).toFloat()
                    while (pos <= len) {
                        val x = a.x + dx * pos / len; val y = a.y + dy * pos / len
                        c.save(); c.translate(x, y); c.rotate(ang)
                        c.drawPath(chevron, paint)
                        c.restore()
                        pos += spacing
                    }
                    next = pos - len
                }
                a.set(b.x, b.y)
            }
        }
    }

    private fun pinBitmap(): BitmapDrawable {
        val s = dp(if (liteMode) 38 else 48)
        val bmp = Bitmap.createBitmap(s, s, Bitmap.Config.ARGB_8888)
        val c = Canvas(bmp)
        val paint = Paint(Paint.ANTI_ALIAS_FLAG).apply { color = 0xFFEA4335.toInt() }
        c.drawCircle(s / 2f, s * 0.35f, s * 0.3f, paint)
        val path = Path().apply {
            moveTo(s * 0.3f, s * 0.5f); lineTo(s * 0.5f, s * 0.9f); lineTo(s * 0.7f, s * 0.5f); close()
        }
        c.drawPath(path, paint)
        c.drawCircle(s / 2f, s * 0.35f, s * 0.12f, Paint(Paint.ANTI_ALIAS_FLAG).apply { color = Color.WHITE })
        return BitmapDrawable(resources, bmp)
    }

    private fun makeBrandBadge(key: String, bgColor: Int, textColor: Int, label: String): BitmapDrawable {
        brandIconCache[key]?.let { return it }
        val s = dp(if (liteMode) 32 else 38)
        val bmp = Bitmap.createBitmap(s, s, Bitmap.Config.ARGB_8888)
        val c = Canvas(bmp)
        val cx = s / 2f
        val cy = s / 2f
        val r = s * 0.44f

        c.drawCircle(cx, cy + dp(1), r, Paint(Paint.ANTI_ALIAS_FLAG).apply { color = 0x55000000 })
        c.drawCircle(cx, cy, r, Paint(Paint.ANTI_ALIAS_FLAG).apply { color = bgColor })
        c.drawCircle(cx, cy, r, Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE
            color = Color.WHITE
            strokeWidth = dp(2).toFloat()
        })

        val txtPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = textColor
            textAlign = Paint.Align.CENTER
            typeface = Typeface.create(Typeface.DEFAULT, Typeface.BOLD)
            textSize = when {
                label.length <= 2 -> s * 0.34f
                label.length == 3 -> s * 0.28f
                else -> s * 0.22f
            }
        }
        val textY = cy - (txtPaint.descent() + txtPaint.ascent()) / 2f
        c.drawText(label, cx, textY, txtPaint)

        val drawable = BitmapDrawable(resources, bmp)
        brandIconCache[key] = drawable
        return drawable
    }

    private fun getStoreBrandIcon(name: String, isGroceryFallback: Boolean = false): BitmapDrawable {
        val t = name.lowercase()
        return when {
            t.contains("атб") || t.contains("atb") ->
                makeBrandBadge("atb", 0xFF0057B8.toInt(), Color.WHITE, "АТБ")
            t.contains("варус") || t.contains("varus") ->
                makeBrandBadge("varus", 0xFFE65100.toInt(), Color.WHITE, "VARUS")
            t.contains("сільпо") || t.contains("сильпо") || t.contains("silpo") ->
                makeBrandBadge("silpo", 0xFFFF6D00.toInt(), Color.WHITE, "Сільпо")
            t.contains("фора") || t.contains("fora") ->
                makeBrandBadge("fora", 0xFF2E7D32.toInt(), Color.WHITE, "ФОРА")
            t.contains("ашан") || t.contains("auchan") ->
                makeBrandBadge("auchan", 0xFFD32F2F.toInt(), Color.WHITE, "АШАН")
            t.contains("novus") || t.contains("новус") ->
                makeBrandBadge("novus", 0xFF388E3C.toInt(), Color.WHITE, "NOVUS")
            t.contains("metro") || t.contains("метро") ->
                makeBrandBadge("metro", 0xFF0D47A1.toInt(), 0xFFFFD600.toInt(), "METRO")
            t.contains("velmart") || t.contains("велмарт") ->
                makeBrandBadge("velmart", 0xFFC62828.toInt(), Color.WHITE, "ВЕЛ")
            t.contains("таврія") || t.contains("таврия") || t.contains("tavria") ->
                makeBrandBadge("tavria", 0xFF00838F.toInt(), Color.WHITE, "ТАВР")
            t.contains("рукавичка") ->
                makeBrandBadge("rukavychka", 0xFFAD1457.toInt(), Color.WHITE, "РУК")
            t.contains("близенько") ->
                makeBrandBadge("blyzenko", 0xFFEF6C00.toInt(), Color.WHITE, "БЛИЗ")
            t.contains("trash") || t.contains("траш") ->
                makeBrandBadge("thrash", 0xFFD50000.toInt(), Color.WHITE, "THRASH")
            t.contains("еко") || t.contains("эко") || t.contains("eko") ->
                makeBrandBadge("eko", 0xFF1B5E20.toInt(), Color.WHITE, "ЕКО")
            isGroceryFallback ->
                makeBrandBadge("shop", 0xFF10B981.toInt(), Color.WHITE, "🛒")
            else -> pinBitmap()
        }
    }

    private fun setupOverlays() {
        mapView.overlays.add(MapEventsOverlay(object : MapEventsReceiver {
            // Короткий тап метку не ставит: если открыта карточка места, он её закрывает
            override fun singleTapConfirmedHelper(p: GeoPoint): Boolean {
                if (placeCard.visibility == View.VISIBLE) { closePlaceCard(); return true }
                return false
            }
            // Метка ставится только долгим нажатием
            override fun longPressHelper(p: GeoPoint): Boolean {
                mapView.performHapticFeedback(android.view.HapticFeedbackConstants.LONG_PRESS)
                dropPin(p)
                return true
            }
        }))
        mapView.overlays.add(CopyrightOverlay(this))
        accCircle = Polygon(mapView).apply {
            fillPaint.color = 0x2660A5FA; outlinePaint.color = Color.TRANSPARENT; outlinePaint.strokeWidth = 0f; isEnabled = false
        }
        trackLine = Polyline(mapView).apply {
            outlinePaint.color = 0x889AA0A6.toInt(); outlinePaint.strokeWidth = dp(4).toFloat(); outlinePaint.strokeCap = Paint.Cap.ROUND
        }
        routeCasing = Polyline(mapView).apply {
            outlinePaint.color = 0xFF0B2A6B.toInt(); outlinePaint.strokeWidth = dp(12).toFloat()
            outlinePaint.strokeCap = Paint.Cap.ROUND; outlinePaint.strokeJoin = Paint.Join.ROUND
        }
        routeLine = Polyline(mapView).apply {
            outlinePaint.color = 0xFF4C8DF6.toInt(); outlinePaint.strokeWidth = dp(7).toFloat()
            outlinePaint.strokeCap = Paint.Cap.ROUND; outlinePaint.strokeJoin = Paint.Join.ROUND
        }
        arrow = Marker(mapView).apply {
            icon = arrowBitmap(); setAnchor(Marker.ANCHOR_CENTER, Marker.ANCHOR_CENTER); setInfoWindow(null); isEnabled = false
        }
        mapView.overlays.add(accCircle); mapView.overlays.add(trackLine); mapView.overlays.add(routeCasing)
        mapView.overlays.add(routeLine); mapView.overlays.add(RouteArrows()); mapView.overlays.add(arrow)
    }

    private fun closePlaceCard() {
        placeCard.visibility = View.GONE
        pendingPoint = null
        if (navCard.visibility != View.VISIBLE) {
            destMarker?.let { mapView.overlays.remove(it) }
            destMarker = null
            mapView.invalidate()
        }
    }

    private fun dropPin(p: GeoPoint) {
        pendingPoint = p
        destMarker?.let { mapView.overlays.remove(it) }
        destMarker = Marker(mapView).apply {
            position = p; icon = pinBitmap(); setAnchor(Marker.ANCHOR_CENTER, Marker.ANCHOR_BOTTOM)
        }
        mapView.overlays.add(destMarker); mapView.invalidate()

        tvPlaceTitle.text = "Выбранная точка"
        tvPlaceSub.text = "Ш: %.4f, Д: %.4f".format(p.latitude, p.longitude)
        placeCard.visibility = View.VISIBLE

        netPool.execute {
            try {
                val ad = JSONObject(httpGet("https://nominatim.openstreetmap.org/reverse?format=json&zoom=18&accept-language=uk&lat=${p.latitude}&lon=${p.longitude}"))
                val name = ad.optString("display_name", "Точка на карте")
                runOnUiThread {
                    if (pendingPoint == p) {
                        val shortName = name.substringBefore(",")
                        tvPlaceTitle.text = shortName
                        tvPlaceSub.text = name
                        destMarker?.icon = getStoreBrandIcon(shortName, false)
                        mapView.invalidate()
                    }
                }
            } catch (_: Exception) {}
        }
    }

    private fun setStart(p: GeoPoint) {
        lat = p.latitude; lon = p.longitude; hasPos = true
        errM = 30.0; distM = 0.0
        trackPts.clear(); trackPts.add(GeoPoint(lat, lon))
        lastTrackLat = lat; lastTrackLon = lon
        trackLine.setPoints(trackPts)
        shownHeading = norm360(sensorHeading + headingOffset)
        lastDrawLat = 0.0; lastDrawLon = 0.0
        dispInit = false; snapSeg = -1; lastRoadMs = 0L
        updateMap()
        updateNearbyStoresOnMap(force = true)
    }

    private val tick = object : Runnable {
        override fun run() {
            val now = System.currentTimeMillis()
            val dt = (now - lastTick) / 1000.0
            lastTick = now
            val obdFresh = obdState == 2 && now - lastObdMs < 3000
            val gpsFresh = now - gpsMs < 5000
            checkAutoNight(now)

            if (rebRadarOn && hasPos) {
                val gpsLostDuration = now - lastGpsFixMs
                if (gpsLostDuration > 4000 && !isRebActive) {
                    isRebActive = true
                    rebBannerCard.visibility = View.VISIBLE
                    if (!rebSpoken) {
                        rebSpoken = true
                        say("Внимание. Обнаружен сбой геопозиции. Переход на инерциальный режим.")
                    }
                } else if (gpsFresh && isRebActive) {
                    isRebActive = false
                    rebBannerCard.visibility = View.GONE
                    rebSpoken = false
                }
            } else {
                if (rebBannerCard.visibility == View.VISIBLE) rebBannerCard.visibility = View.GONE
            }

            val v = when {
                obdFresh -> obdKmh / 3.6 * speedScale
                gpsFresh -> gpsSpeed
                else -> 0.0
            }
            headingDeg = norm360(sensorHeading + headingOffset)
            curV = v

            if (hasPos && v > 0.3) {
                val d = v * dt
                val h = Math.toRadians(headingDeg)
                lat += Math.toDegrees(d * cos(h) / 6371000.0)
                lon += Math.toDegrees(d * sin(h) / (6371000.0 * cos(Math.toRadians(lat))))
                distM += d
                errM = minOf(errM + d * 0.03, 3000.0)
                snapToRoad(v, gpsFresh)
                val tx = (lat - lastTrackLat) * 110540.0
                val ty = (lon - lastTrackLon) * 111320.0 * cos(Math.toRadians(lat))
                val minSq = if (liteMode) 100.0 else 36.0
                if (tx * tx + ty * ty > minSq) {
                    trackPts.add(GeoPoint(lat, lon))
                    lastTrackLat = lat; lastTrackLon = lon
                    val maxPts = if (liteMode) 300 else 900
                    if (trackPts.size > maxPts) trackPts.subList(0, maxPts / 4).clear()
                    trackLine.setPoints(trackPts)
                }
            }
            updateMap()
            navUpdate()
            updateRoadInfo(now, v * 3.6)
            val kmhNow = v * 3.6
            if (kmhNow < 3.0) sheetAutoDone = false
            else if (kmhNow > 25.0 && !sheetAutoDone) {
                sheetAutoDone = true
                if (sheetExpanded && !searchEt.hasFocus() && !resultsMode) setSheetExpanded(false)
            }
            updateStreet()
            updateNearbyStoresOnMap(force = false)
            updateRoads()
            pushCarState(v * 3.6)

            val spdStr = "%.0f".format(v * 3.6)
            if (spdStr != lastSpeedStr) {
                lastSpeedStr = spdStr
                tvSpeed.text = spdStr
            }

            if (obdFresh) {
                val rpmStr = "RPM: %.0f".format(obdRpm)
                val tempStr = "Temp: ${obdTemp}°C"
                if (rpmStr != lastRpmStr) { lastRpmStr = rpmStr; tvRpm.text = rpmStr }
                if (tempStr != lastTempStr) {
                    lastTempStr = tempStr
                    tvTemp.text = tempStr
                    tvTemp.setTextColor(if (obdTemp > tempAlertLimit) Color.RED else Color.WHITE)
                }
            } else {
                if (lastRpmStr != "RPM: --") { lastRpmStr = "RPM: --"; tvRpm.text = lastRpmStr }
                if (lastTempStr != "Temp: --°C") {
                    lastTempStr = "Temp: --°C"; tvTemp.text = lastTempStr; tvTemp.setTextColor(Color.WHITE)
                }
            }

            val infoStr = if (!hasPos) "Жду GPS…" else "Курс %.0f° · %.1f км\n%s".format(headingDeg, distM / 1000,
                if (gpsFresh) "GPS ±%.0f м".format(gpsAcc) else "Без GPS (РЭБ) · по приборам ~±%.0f м".format(errM))
            if (infoStr != lastInfoStr) {
                lastInfoStr = infoStr
                tvInfo.text = infoStr
            }

            val gpsStr = if (gpsFresh) "● GPS" else "● GPS нет"
            if (gpsStr != lastGpsStr) {
                lastGpsStr = gpsStr; tvGps.text = gpsStr
                tvGps.setTextColor(if (gpsFresh) 0xFF4ADE80.toInt() else 0xFF94A3B8.toInt())
            }
            val obdStr = when { obdFresh -> "● OBD"; obdState == 1 -> "● OBD…"; obdState == 3 -> "● OBD ошибка"; else -> "● OBD нет" }
            if (obdStr != lastObdStr) {
                lastObdStr = obdStr; tvObd.text = obdStr
                tvObd.setTextColor(when { obdFresh -> 0xFF4ADE80.toInt(); obdState == 1 -> 0xFFFACC15.toInt()
                    obdState == 3 -> 0xFFF87171.toInt(); else -> 0xFF94A3B8.toInt() })
            }

            ui.postDelayed(this, if (liteMode) 400L else 250L)
        }
    }

    private fun updateNearbyStoresOnMap(force: Boolean) {
        if (!hasPos || !isInUkraine(lat, lon) || poiBusy) return
        val now = System.currentTimeMillis()
        val interval = if (liteMode) 35_000L else 20_000L
        if (!force && (now - lastPoiMs < interval || distM(lat, lon, lastPoiLat, lastPoiLon) < 700)) return

        poiBusy = true
        lastPoiMs = now
        lastPoiLat = lat
        lastPoiLon = lon
        val la = lat
        val lo = lon
        val radius = if (liteMode) 1500 else 2000
        val limit = if (liteMode) 25 else 50

        netPool.execute {
            try {
                val query = """[out:json][timeout:10];area["ISO3166-1"="UA"][admin_level=2]->.ua;""" +
                    """(nwr["shop"~"supermarket|convenience|grocery"](area.ua)(around:$radius,$la,$lo););""" +
                    "out center $limit;"
                val els = JSONObject(httpGet("https://overpass-api.de/api/interpreter?data=" + URLEncoder.encode(query, "UTF-8")))
                    .getJSONArray("elements")

                val foundStores = ArrayList<Triple<String, String, GeoPoint>>()
                for (i in 0 until els.length()) {
                    val e = els.getJSONObject(i)
                    val tg = e.optJSONObject("tags") ?: continue
                    val plat: Double
                    val plon: Double
                    if (e.has("lat")) {
                        plat = e.getDouble("lat")
                        plon = e.getDouble("lon")
                    } else {
                        val c = e.optJSONObject("center") ?: continue
                        plat = c.getDouble("lat")
                        plon = c.getDouble("lon")
                    }
                    if (!isInUkraine(plat, plon)) continue
                    val nm = tg.optString("name").ifBlank { tg.optString("brand") }.ifBlank { "Продуктовый магазин" }
                    val addr = listOf(tg.optString("addr:street"), tg.optString("addr:housenumber"))
                        .filter { it.isNotBlank() }.joinToString(" ")
                    foundStores.add(Triple(nm, addr, GeoPoint(plat, plon)))
                }

                runOnUiThread {
                    poiData.clear()
                    for ((name, addr, pt) in foundStores) poiData.add(Poi(name, addr, pt))
                    rebuildPoiMarkers()
                }
            } catch (_: Exception) {
            } finally {
                poiBusy = false
            }
        }
    }

    private val frameCb = object : Choreographer.FrameCallback {
        override fun doFrame(t: Long) {
            val frameStep = if (liteMode) 50_000_000L else 30_000_000L
            if (t - lastFrameNs >= frameStep) {
                val dt = ((t - lastFrameNs) / 1e9).coerceIn(0.001, 0.25)
                lastFrameNs = t
                renderFrame(dt)
            }
            Choreographer.getInstance().postFrameCallback(this)
        }
    }

    // Один проход на кадр: плавно подтягиваем показанную позицию/курс к модели и перерисовываем только при изменениях.
    private fun renderFrame(dt: Double) {
        if (!hasPos || !dispInit) return

        val a = 1.0 - Math.exp(-dt / (if (liteMode) 0.22 else 0.14))
        val dLa = lat - dispLat
        val dLo = lon - dispLon
        if (abs(dLa) > 0.002 || abs(dLo) > 0.002) { dispLat = lat; dispLon = lon }
        else { dispLat += dLa * a; dispLon += dLo * a }

        val target = norm360(sensorHeading + headingOffset)
        val diff = norm180(target - shownHeading)
        val startThr = if (curV > 1.0) (if (liteMode) 2.0 else 1.0) else 8.0
        if (!rotating && abs(diff) > startThr) rotating = true
        var rotated = false
        if (rotating) {
            shownHeading = norm360(shownHeading + diff * (1.0 - Math.exp(-dt / 0.16)))
            if (abs(norm180(target - shownHeading)) < 0.3) rotating = false
            rotated = true
        }

        val posMoved = abs(dispLat - drawnLat) > 2e-7 || abs(dispLon - drawnLon) > 2e-7
        var changed = false

        if (posMoved) {
            arrow.position.setCoords(dispLat, dispLon)
            drawnLat = dispLat; drawnLon = dispLon
            changed = true
        }

        if (!liteMode) {
            val nowMs = System.currentTimeMillis()
            if (nowMs - lastCircleMs > 600 && (posMoved || abs(errM - lastCircleErr) > 3)) {
                lastCircleMs = nowMs; lastCircleErr = errM
                updateCircle()
                changed = true
            }
        }

        if (follow) {
            var needCenter = posMoved || !wasFollow
            if (rotateOn) {
                if (rotated || !wasFollow) { mapView.mapOrientation = (-shownHeading).toFloat(); needCenter = true }
                if (arrow.rotation != 0f) arrow.rotation = 0f
            } else if (rotated) {
                arrow.rotation = (-shownHeading).toFloat()
            }
            if (autoZoom) {
                if (!wasFollow) dispZoom = mapView.zoomLevelDouble
                dispZoom += (targetZoom() - dispZoom) * (1.0 - Math.exp(-dt / 1.3))
                if (abs(dispZoom - mapView.zoomLevelDouble) > 0.03) { mapView.controller.setZoom(dispZoom); needCenter = true }
            }
            val wantOff = if (rotateOn && mapView.height > 0) mapView.height * (0.04 + 0.14 * minOf(curV / 12.0, 1.0)) else 0.0
            if (abs(wantOff - dispOff) > 0.5) { dispOff += (wantOff - dispOff) * (1.0 - Math.exp(-dt / 0.5)); needCenter = true }
            if (needCenter) {
                var cLat = dispLat; var cLon = dispLon
                if (dispOff > 0.5 && mapView.width > 0) {
                    val b = mapView.projection.fromPixels(mapView.width / 2, mapView.height / 2 + dispOff.toInt())
                    val cc = mapView.mapCenter
                    cLat -= b.latitude - cc.latitude; cLon -= b.longitude - cc.longitude
                }
                mapView.controller.setCenter(GeoPoint(cLat, cLon))
            }
        } else if (rotated) {
            arrow.rotation = (-shownHeading).toFloat()
        }
        if (poiData.isNotEmpty()) {
            val z = mapView.zoomLevelDouble
            if ((abs(z - lastClusterZoom) > 0.6 || ((z < 15.8) != (lastClusterZoom < 15.8))) &&
                System.currentTimeMillis() - lastRebuildMs > 400) { rebuildPoiMarkers(); changed = true }
        }
        wasFollow = follow
        if (changed || rotated) mapView.invalidate()
    }

    private fun targetZoom(): Double {
        val kmh = curV * 3.6
        var z = (18.0 - kmh * 0.022).coerceIn(15.3, 18.0)
        if (steps.isNotEmpty() && navNextDist < 180.0 && kmh < 90.0) z = minOf(z + 0.8, 18.6)
        return z
    }

    private fun setRouteLine(pts: List<GeoPoint>) {
        routeCasing.setPoints(pts)
        routeLine.setPoints(pts)
    }

    private fun clusterIcon(n: Int): BitmapDrawable = clusterIcons.getOrPut(n) {
        val sz = dp(40)
        val bmp = Bitmap.createBitmap(sz, sz, Bitmap.Config.ARGB_8888)
        val c = Canvas(bmp)
        c.drawCircle(sz / 2f, sz / 2f, sz / 2f - dp(1), Paint(Paint.ANTI_ALIAS_FLAG).apply { color = Color.WHITE })
        c.drawCircle(sz / 2f, sz / 2f, sz / 2f - dp(4), Paint(Paint.ANTI_ALIAS_FLAG).apply { color = 0xFF2563EB.toInt() })
        val tp = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE; textSize = dp(14).toFloat(); typeface = Typeface.DEFAULT_BOLD; textAlign = Paint.Align.CENTER
        }
        c.drawText(n.toString(), sz / 2f, sz / 2f - (tp.descent() + tp.ascent()) / 2f, tp)
        BitmapDrawable(resources, bmp)
    }

    // Магазины: при отдалении соседние метки сливаются в кружок с числом
    private fun rebuildPoiMarkers() {
        lastRebuildMs = System.currentTimeMillis()
        for (m in poiMarkers) mapView.overlays.remove(m)
        poiMarkers.clear()
        val z = mapView.zoomLevelDouble
        lastClusterZoom = z
        val groups = LinkedHashMap<Long, ArrayList<Poi>>()
        val cell = dp(52)
        val pt = android.graphics.Point()
        val proj = mapView.projection
        for ((i, po) in poiData.withIndex()) {
            val key = if (z < 15.8) {
                proj.toPixels(po.pt, pt)
                ((pt.x / cell).toLong() shl 32) xor ((pt.y / cell).toLong() and 0xffffffffL)
            } else i.toLong() + (1L shl 62)
            groups.getOrPut(key) { ArrayList() }.add(po)
        }
        val insertIdx = (mapView.overlays.indexOf(accCircle)).coerceAtLeast(1)
        for (g in groups.values) {
            val m = Marker(mapView)
            if (g.size == 1) {
                val po = g[0]
                m.position = po.pt
                m.icon = getStoreBrandIcon(po.name, isGroceryFallback = true)
                m.setAnchor(Marker.ANCHOR_CENTER, Marker.ANCHOR_CENTER)
                m.title = po.name
                m.subDescription = po.addr
                m.setOnMarkerClickListener { marker, _ ->
                    pendingPoint = marker.position
                    tvPlaceTitle.text = marker.title ?: "Магазин"
                    val d = distM(lat, lon, marker.position.latitude, marker.position.longitude)
                    val sub = marker.subDescription
                    tvPlaceSub.text = if (!sub.isNullOrBlank()) "${fmtDist(d)} · $sub" else fmtDist(d)
                    placeCard.visibility = View.VISIBLE
                    true
                }
            } else {
                var sLa = 0.0; var sLo = 0.0
                for (po in g) { sLa += po.pt.latitude; sLo += po.pt.longitude }
                val cp = GeoPoint(sLa / g.size, sLo / g.size)
                m.position = cp
                m.icon = clusterIcon(minOf(g.size, 99))
                m.setAnchor(Marker.ANCHOR_CENTER, Marker.ANCHOR_CENTER)
                m.setOnMarkerClickListener { _, _ ->
                    follow = false; mapView.mapOrientation = 0f; applyRotation()
                    mapView.controller.setCenter(cp)
                    mapView.controller.setZoom(minOf(mapView.zoomLevelDouble + 2.0, 18.0))
                    true
                }
            }
            poiMarkers.add(m)
            mapView.overlays.add(insertIdx, m)
        }
        mapView.invalidate()
    }

    private fun updateCircle() {
        val r = errM.coerceIn(5.0, 300.0)
        val kx = cos(Math.toRadians(dispLat)) * 111320.0
        val pts = ArrayList<GeoPoint>(36)
        for (i in 0 until 36) {
            val ang = i * Math.PI / 18.0
            pts.add(GeoPoint(dispLat + r * sin(ang) / 110540.0, dispLon + r * cos(ang) / kx))
        }
        accCircle.points = pts
        accCircle.isEnabled = true
    }

    private fun applyRotation() {
        if (!hasPos) return
        if (follow && rotateOn) { mapView.mapOrientation = (-shownHeading).toFloat(); arrow.rotation = 0f }
        else { if (follow) mapView.mapOrientation = 0f; arrow.rotation = (-shownHeading).toFloat(); mapView.invalidate() }
    }

    private fun updateMap() {
        if (!hasPos) return
        if (!dispInit) {
            dispLat = lat; dispLon = lon; dispInit = true
            drawnLat = 0.0; drawnLon = 0.0
            arrow.position = GeoPoint(lat, lon)
        }
        arrow.isEnabled = true
        if (follow && firstFollow) { mapView.controller.setZoom(17.0); firstFollow = false; applyRotation() }
    }

    private fun fastDist(a: Double, b: Double, c: Double, d: Double): Double {
        val dy = (c - a) * 110540.0
        val dx = (d - b) * 111320.0 * cos(Math.toRadians((a + c) / 2))
        return sqrt(dx * dx + dy * dy)
    }

    // ---- Привязка к ближайшей дороге (map matching) ----
    private fun snapToRoad(v: Double, gpsFresh: Boolean) {
        val r = roads ?: return
        if (v < 1.5) return
        val kx = cos(Math.toRadians(lat)) * 111320.0
        val ky = 110540.0
        val maxD = if (gpsFresh) minOf(maxOf(15.0, gpsAcc * 1.5), 35.0) else minOf(maxOf(20.0, errM * 1.2), 50.0)
        val hd0 = headingDeg
        var best = -1
        var bestScore = Double.MAX_VALUE
        var bestPx = 0.0; var bestPy = 0.0; var bestBrg = 0.0; var bestAng = 0.0
        for (i in 0 until r.n) {
            val ax = (r.aLo[i] - lon) * kx; val ay = (r.aLa[i] - lat) * ky
            val bx = (r.bLo[i] - lon) * kx; val by = (r.bLa[i] - lat) * ky
            if ((ax > maxD && bx > maxD) || (ax < -maxD && bx < -maxD) || (ay > maxD && by > maxD) || (ay < -maxD && by < -maxD)) continue
            val dx = bx - ax; val dy = by - ay
            val l2 = dx * dx + dy * dy
            if (l2 < 1.0) continue
            val t = (-(ax * dx + ay * dy) / l2).coerceIn(0.0, 1.0)
            val px = ax + t * dx; val py = ay + t * dy
            val d = sqrt(px * px + py * py)
            if (d > maxD) continue
            val brg = Math.toDegrees(atan2(dx, dy))
            val hd = abs(norm180(brg - hd0))
            val ang = minOf(hd, 180.0 - hd)
            if (ang > 55.0) continue
            val near = snapSeg >= 0 && abs(i - snapSeg) <= 1
            val score = d + ang * 0.3 + (if (near) 0.0 else 6.0)
            if (score < bestScore) {
                bestScore = score; best = i
                bestPx = px; bestPy = py; bestBrg = brg; bestAng = ang
            }
        }
        if (best < 0) { snapSeg = -1; return }
        snapSeg = best
        snapMs = System.currentTimeMillis()
        val wi = r.segWay[best]
        curLimit = r.wayLim[wi]; curRoadName = r.wayName[wi]
        snapUx = sin(Math.toRadians(bestBrg)); snapUy = cos(Math.toRadians(bestBrg))
        lat += 0.35 * bestPy / ky
        lon += 0.35 * bestPx / kx
        if (v > 3.0 && bestAng < 25.0) {
            val dir = if (abs(norm180(bestBrg - hd0)) <= 90.0) bestBrg else bestBrg + 180.0
            headingOffset = norm180(headingOffset + 0.03 * norm180(dir - hd0))
        }
    }

    private fun parseLimit(t: String, hw: String): Int {
        val v = when (t.trim()) {
            "UA:urban" -> 50; "UA:rural" -> 90; "UA:motorway" -> 130; "UA:living_street" -> 20
            else -> t.filter { it.isDigit() }.take(3).toIntOrNull() ?: 0
        }
        if (v in 5..140) return v
        return if (hw == "motorway") 130 else 0
    }

    private fun updateRoadInfo(now: Long, kmh: Double) {
        val fresh = snapSeg >= 0 && now - snapMs < 4000
        val lim = if (fresh) curLimit else 0
        val nm = if (fresh) curRoadName else ""
        roadNameFresh = nm.isNotBlank()
        val limStr = if (lim > 0) lim.toString() else ""
        if (limStr != lastLimStr) {
            lastLimStr = limStr; tvLimit.text = limStr
            tvLimit.visibility = if (lim > 0) View.VISIBLE else View.GONE
        }
        val over = lim > 0 && kmh > lim + 2
        if (over != overSpeed) {
            overSpeed = over
            tvSpeed.setTextColor(if (over) 0xFFF87171.toInt() else 0xFF60A5FA.toInt())
        }
        if (nm.isNotBlank() && nm != street) { street = nm; tvStreet.text = nm }
    }

    private fun updateRoads() {
        if (!hasPos || roadBusy) return
        val now = System.currentTimeMillis()
        if (now - lastRoadMs < (if (liteMode) 20_000L else 10_000L)) return
        val radius = if (liteMode) 450 else 650
        if (roads != null && fastDist(lat, lon, lastRoadLat, lastRoadLon) < radius * 0.45) return
        roadBusy = true; lastRoadMs = now; lastRoadLat = lat; lastRoadLon = lon
        val la = lat; val lo = lon
        netPool.execute {
            try {
                val q = """[out:json][timeout:12];way["highway"~"motorway|trunk|primary|secondary|tertiary|unclassified|residential|living_street|service"]["service"!~"parking_aisle|driveway"](around:$radius,$la,$lo);out geom qt;"""
                val els = JSONObject(httpGet("https://overpass-api.de/api/interpreter?data=" + URLEncoder.encode(q, "UTF-8")))
                    .getJSONArray("elements")
                var n = 0
                var nWays = 0
                for (i in 0 until els.length()) {
                    val g = els.getJSONObject(i).optJSONArray("geometry") ?: continue
                    if (g.length() > 1) { n += g.length() - 1; nWays++ }
                }
                val aLa = DoubleArray(n); val aLo = DoubleArray(n); val bLa = DoubleArray(n); val bLo = DoubleArray(n)
                val segWay = IntArray(n)
                val wayLim = IntArray(nWays)
                val wayName = Array(nWays) { "" }
                var k = 0
                var w = 0
                for (i in 0 until els.length()) {
                    val e = els.getJSONObject(i)
                    val g = e.optJSONArray("geometry") ?: continue
                    if (g.length() < 2) continue
                    val tg = e.optJSONObject("tags")
                    wayLim[w] = parseLimit(tg?.optString("maxspeed", "") ?: "", tg?.optString("highway", "") ?: "")
                    wayName[w] = tg?.optString("name", "") ?: ""
                    var pLa = g.getJSONObject(0).getDouble("lat")
                    var pLo = g.getJSONObject(0).getDouble("lon")
                    for (j in 1 until g.length()) {
                        val o = g.getJSONObject(j)
                        val cLa = o.getDouble("lat"); val cLo = o.getDouble("lon")
                        aLa[k] = pLa; aLo[k] = pLo; bLa[k] = cLa; bLo[k] = cLo; segWay[k] = w; k++
                        pLa = cLa; pLo = cLo
                    }
                    w++
                }
                roads = Roads(n, aLa, aLo, bLa, bLo, segWay, wayLim, wayName)
            } catch (_: Exception) {
            } finally {
                roadBusy = false
            }
        }
    }

    private var locDialog: AlertDialog? = null
    private var permAsked = false

    private fun checkLocation() {
        if (!hasLocPerm()) {
            if (!permAsked) { permAsked = true; ActivityCompat.requestPermissions(this, arrayOf(Manifest.permission.ACCESS_FINE_LOCATION), 1) }
            return
        }
        if (!LocationManagerCompat.isLocationEnabled(lm)) {
            if (locDialog?.isShowing != true) {
                locDialog = AlertDialog.Builder(this).setTitle("Геолокация выключена")
                    .setMessage("Включить местоположение?")
                    .setPositiveButton("Включить") { _, _ -> startActivity(Intent(Settings.ACTION_LOCATION_SOURCE_SETTINGS)) }
                    .setNegativeButton("Позже", null).show()
            }
            return
        }
        locDialog?.dismiss(); locDialog = null; startLocation()
    }

    private fun showPermDenied() {
        if (locDialog?.isShowing == true) return
        locDialog = AlertDialog.Builder(this).setTitle("Нет доступа к геопозиции")
            .setMessage("Разреши доступ в настройках приложения.")
            .setPositiveButton("Настройки") { _, _ -> startActivity(Intent(Settings.ACTION_APPLICATION_DETAILS_SETTINGS, Uri.parse("package:$packageName"))) }
            .setNegativeButton("Позже", null).show()
    }

    private fun hasLocPerm() = ContextCompat.checkSelfPermission(this, Manifest.permission.ACCESS_FINE_LOCATION) == PackageManager.PERMISSION_GRANTED

    @SuppressLint("MissingPermission")
    private fun startLocation() {
        if (locStarted || !hasLocPerm()) return
        try {
            if (!hasPos) {
                val last = listOf(LocationManager.GPS_PROVIDER, LocationManager.NETWORK_PROVIDER, LocationManager.PASSIVE_PROVIDER)
                    .mapNotNull { try { lm.getLastKnownLocation(it) } catch (_: Exception) { null } }.minByOrNull { it.accuracy }
                if (last != null) { setStart(GeoPoint(last.latitude, last.longitude)); errM = last.accuracy.toDouble().coerceAtLeast(30.0) }
            }
            lm.requestLocationUpdates(LocationManager.GPS_PROVIDER, 1000L, 0f, locListener, Looper.getMainLooper())
            locStarted = true
        } catch (_: Exception) {}
    }

    private val locListener = object : LocationListener {
        override fun onLocationChanged(l: Location) { handleFix(l) }
        override fun onProviderEnabled(p: String) { checkLocation() }
        override fun onProviderDisabled(p: String) { checkLocation() }
        @Deprecated("old API") override fun onStatusChanged(p: String?, s: Int, e: Bundle?) {}
    }

    private fun handleFix(l: Location) {
        if (l.provider == LocationManager.NETWORK_PROVIDER) {
            if (!hasPos) { setStart(GeoPoint(l.latitude, l.longitude)); errM = l.accuracy.toDouble().coerceAtLeast(30.0) }
            return
        }
        if (l.accuracy > (if (hasPos) 30f else 40f)) return
        val now = System.currentTimeMillis()
        lastGpsFixMs = now
        gpsMs = now; gpsAcc = l.accuracy.toDouble(); gpsSpeed = if (l.hasSpeed()) l.speed.toDouble() else 0.0
        val a = gpsAcc.coerceAtLeast(3.0)
        if (!hasPos) { setStart(GeoPoint(l.latitude, l.longitude)); errM = a }
        else {
            val k0 = errM * errM / (errM * errM + a * a)
            val k = if (gpsSpeed < 0.5) k0 * 0.3 else k0
            var dLa = l.latitude - lat
            var dLo = l.longitude - lon
            if (snapSeg >= 0 && now - snapMs < 2500) {
                // на дороге доверяем GPS только вдоль дороги, поперёк держит привязка
                val kx = cos(Math.toRadians(lat)) * 111320.0
                val ky = 110540.0
                val along = dLo * kx * snapUx + dLa * ky * snapUy
                dLo = along * snapUx / kx; dLa = along * snapUy / ky
            }
            lat += k * dLa; lon += k * dLo
            errM = sqrt(1.0 / (1.0 / (errM * errM) + 1.0 / (a * a)))
        }
        if (l.hasBearing() && l.speed > 3f) {
            val target = norm180(l.bearing.toDouble() - sensorHeading)
            headingOffset = norm180(headingOffset + (if (l.speed > 6f) 0.3 else 0.15) * norm180(target - headingOffset))
        }
    }

    override fun onSensorChanged(e: SensorEvent) {
        val vals = if (e.values.size > 4) { System.arraycopy(e.values, 0, rv4, 0, 4); rv4 } else e.values
        SensorManager.getRotationMatrixFromVector(rotM, vals)
        SensorManager.remapCoordinateSystem(rotM, SensorManager.AXIS_X, SensorManager.AXIS_Z, rotM2)
        SensorManager.getOrientation(rotM2, orient)
        var az = Math.toDegrees(orient[0].toDouble())
        if (hasPos) {
            val nowMs = System.currentTimeMillis()
            if (nowMs - declMs > 60_000L) {
                decl = GeomagneticField(lat.toFloat(), lon.toFloat(), 0f, nowMs).declination.toDouble()
                declMs = nowMs
            }
            az += decl
        }
        val a = Math.toRadians(az)
        sinSum = sinSum * 0.75 + sin(a) * 0.25; cosSum = cosSum * 0.75 + cos(a) * 0.25
        sensorHeading = Math.toDegrees(atan2(sinSum, cosSum))
    }
    override fun onAccuracyChanged(s: Sensor?, a: Int) {}

    private fun httpGet(u: String): String {
        val c = URL(u).openConnection() as HttpURLConnection
        c.setRequestProperty("User-Agent", "SteepRapMap/1.0")
        c.connectTimeout = 7000; c.readTimeout = 10000
        try {
            if (c.responseCode !in 200..299) throw Exception("HTTP ${c.responseCode}")
            return c.inputStream.bufferedReader().use { it.readText() }
        } finally {
            c.disconnect()
        }
    }

    private class Hit(val d: Double, val title: String, val sub: String, val p: GeoPoint)
    private class Cat(val words: List<String>, val tags: String, val label: String)
    private val cats = listOf(
        Cat(listOf("атб", "atb", "атб-маркет"), """["name"~"АТБ|ATB",i]""", "АТБ Маркет"),
        Cat(listOf("варус", "varus"), """["name"~"Варус|Varus|VARUS",i]""", "Варус"),
        Cat(listOf("сильпо", "silpo", "сільпо"), """["name"~"Сільпо|Сильпо|Silpo",i]""", "Сильпо"),
        Cat(listOf("фора", "fora"), """["name"~"Фора|Fora",i]""", "Фора"),
        Cat(listOf("ашан", "auchan"), """["name"~"Ашан|Auchan",i]""", "Ашан"),
        Cat(listOf("новус", "novus"), """["name"~"Novus|Новус",i]""", "Novus"),
        Cat(listOf("продукты", "продукти", "магазин", "супермаркет"), """["shop"~"supermarket|convenience|grocery"]""", "Продуктовый магазин"),
        Cat(listOf("банкомат", "банкоматы", "атм", "atm"), """["amenity"="atm"]""", "Банкомат"),
        Cat(listOf("аптека", "аптеки"), """["amenity"="pharmacy"]""", "Аптека"),
        Cat(listOf("заправка", "азс", "бензин"), """["amenity"="fuel"]""", "АЗС"),
        Cat(listOf("кафе"), """["amenity"="cafe"]""", "Кафе"),
        Cat(listOf("ресторан"), """["amenity"="restaurant"]""", "Ресторан"),
        Cat(listOf("парковка", "паркинг"), """["amenity"="parking"]""", "Парковка"),
        Cat(listOf("банк"), """["amenity"="bank"]""", "Банк"),
        Cat(listOf("автомойка", "мойка"), """["amenity"="car_wash"]""", "Автомойка")
    )

    private class Sug(val title: String, val sub: String, val p: GeoPoint, val icon: String, val dist: Double)

    private fun catIcon(label: String) = when (label) {
        "Банкомат" -> "🏧"; "Аптека" -> "💊"; "АЗС" -> "⛽"; "Кафе" -> "☕"; "Ресторан" -> "🍽️"
        "Парковка" -> "🅿️"; "Банк" -> "🏦"; "Автомойка" -> "🚿"; else -> "🛒"
    }

    private fun osmIcon(v: String) = when (v) {
        "fuel" -> "⛽"; "pharmacy" -> "💊"; "cafe" -> "☕"; "restaurant", "fast_food" -> "🍽️"
        "supermarket", "convenience", "mall" -> "🛒"; "bank" -> "🏦"; "atm" -> "🏧"; "parking" -> "🅿️"
        "city", "town", "village", "suburb", "hamlet" -> "🏙️"; "hospital", "clinic" -> "🏥"
        "station", "bus_station" -> "🚉"; else -> "📍"
    }

    // Категория/сеть только если запрос из одного слова: «атб», «аптека», «азс»; остальное — адреса и места
    private fun findCat(q: String): Cat? {
        val ql = q.lowercase().trim()
        if (ql.isEmpty() || ql.contains(" ")) return null
        return cats.firstOrNull { c -> c.words.any { w -> w == ql || (ql.length >= 3 && w.startsWith(ql)) } }
    }

    private fun nearby(q: String, limit: Int, bLat: Double, bLon: Double): List<Sug> {
        val cat = findCat(q) ?: return emptyList()
        val la = bLat; val lo = bLon
        val uaArea = """area["ISO3166-1"="UA"][admin_level=2]->.ua;"""
        val cnt = if (liteMode) 40 else 80
        val data = "[out:json][timeout:10];$uaArea(nwr${cat.tags}(area.ua)(around:8000,$la,$lo););out center $cnt;"
        val els = JSONObject(httpGet("https://overpass-api.de/api/interpreter?data=" + URLEncoder.encode(data, "UTF-8")))
            .getJSONArray("elements")
        val hits = ArrayList<Sug>()
        for (i in 0 until els.length()) {
            val e = els.getJSONObject(i)
            val tg = e.optJSONObject("tags") ?: continue
            val plat: Double; val plon: Double
            if (e.has("lat")) { plat = e.getDouble("lat"); plon = e.getDouble("lon") }
            else { val c = e.optJSONObject("center") ?: continue; plat = c.getDouble("lat"); plon = c.getDouble("lon") }
            if (!isInUkraine(plat, plon)) continue
            val nm = tg.optString("name").ifBlank { tg.optString("brand") }.ifBlank { cat.label }
            val addr = listOf(tg.optString("addr:street"), tg.optString("addr:housenumber")).filter { it.isNotBlank() }.joinToString(" ")
            hits.add(Sug(nm, addr.ifBlank { cat.label }, GeoPoint(plat, plon), catIcon(cat.label), fastDist(la, lo, plat, plon)))
        }
        return hits.sortedBy { it.dist }
            .distinctBy { "${it.title}|${(it.p.latitude * 2000).toInt()}|${(it.p.longitude * 2000).toInt()}" }
            .take(limit)
    }

    // Центр поиска: моя позиция (если в Украине) -> центр карты (если в Украине) -> центр Украины
    private fun biasPoint(): Pair<Double, Double> {
        if (hasPos && isInUkraine(lat, lon)) return Pair(lat, lon)
        val c = mapView.mapCenter
        if (isInUkraine(c.latitude, c.longitude)) return Pair(c.latitude, c.longitude)
        return Pair(48.38, 31.16)
    }

    // «Криворожская улица» -> «криворізька вулиця»: чтобы находились украинские названия
    private fun ukVariant(q: String): String {
        var t = " " + q.lowercase().trim() + " "
        val words = listOf(
            " улица " to " вулиця ", " ул. " to " вулиця ", " ул " to " вулиця ", " переулок " to " провулок ",
            " пер. " to " провулок ", " площадь " to " площа ", " набережная " to " набережна ", " шоссе " to " шосе ",
            " пр-т " to " проспект ", " г. " to " ", " город " to " ",
            " днепр " to " дніпро ", " днепропетровск " to " дніпро ", " киев " to " київ ", " харьков " to " харків ",
            " одесса " to " одеса ", " львов " to " львів ", " запорожье " to " запоріжжя ", " николаев " to " миколаїв ",
            " винница " to " вінниця ", " кривой рог " to " кривий ріг "
        )
        for ((x, y) in words) t = t.replace(x, y)
        val stems = listOf("криворожск" to "криворізьк", "днепровск" to "дніпровськ", "харьковск" to "харківськ",
            "киевск" to "київськ", "одесск" to "одеськ", "львовск" to "львівськ", "запорожск" to "запорізьк")
        t = t.trim().split(" ").joinToString(" ") { w0 ->
            var w = w0
            for ((x, y) in stems) if (w.startsWith(x)) { w = y + w.substring(x.length); break }
            when {
                w.length > 5 && w.endsWith("ськая") -> w.dropLast(1)
                w.length > 5 && w.endsWith("ськое") -> w.dropLast(2) + "е"
                w.length > 5 && w.endsWith("ская") -> w.dropLast(4) + "ська"
                w.length > 5 && w.endsWith("ский") -> w.dropLast(4) + "ський"
                else -> w
            }
        }
        return t
    }

    private fun geocode(q: String, limit: Int, bLat: Double, bLon: Double): List<Sug> {
        val userUa = hasPos && isInUkraine(lat, lon)
        val items = ArrayList<Sug>()
        val full = limit >= 10
        val vq = ukVariant(q)
        val qs = listOf(q, vq).distinctBy { it.lowercase().trim() }
        val localBox = "${bLon - 0.5},${bLat - 0.35},${bLon + 0.5},${bLat + 0.35}"   // minLon,minLat,maxLon,maxLat (~35 км вокруг тебя)
        val uaBox = "22.13,44.35,40.23,52.38"

        fun photon(text: String, box: String) {
            try {
                val enc = URLEncoder.encode(text, "UTF-8")
                val fs = JSONObject(httpGet("https://photon.komoot.io/api/?limit=15&bbox=$box&lat=$bLat&lon=$bLon&zoom=14&location_bias_scale=0.6&q=$enc")).getJSONArray("features")
                for (i in 0 until fs.length()) {
                    val f = fs.getJSONObject(i)
                    val pr = f.getJSONObject("properties")
                    val cc = pr.optString("countrycode", "").uppercase()
                    val country = pr.optString("country", "").lowercase()
                    val c = f.getJSONObject("geometry").getJSONArray("coordinates")
                    val pLon = c.getDouble(0)
                    val pLat = c.getDouble(1)
                    if (!isInUkraine(pLat, pLon)) continue
                    if (cc.isNotEmpty() && cc != "UA" && !(pLat in 44.35..46.25 && pLon in 32.45..36.65)) continue
                    if (country.contains("россия") || country.contains("russia") || country.contains("беларусь") || country.contains("belarus") || country.contains("poland") || country.contains("польша") || country.contains("romania") || country.contains("moldova")) continue
                    val name = pr.optString("name")
                    val line = listOf(pr.optString("street"), pr.optString("housenumber")).filter { it.isNotBlank() }.joinToString(" ")
                    val title = if (name.isNotBlank()) name else line
                    if (title.isBlank()) continue
                    val place = pr.optString("city").ifBlank { pr.optString("district") }.ifBlank { pr.optString("county") }
                    val sub = listOf(if (name.isNotBlank()) line else "", place, pr.optString("state"))
                        .filter { it.isNotBlank() && it != title }.distinct().joinToString(", ")
                    val dist = if (userUa) fastDist(lat, lon, pLat, pLon) else -1.0
                    items.add(Sug(title, sub, GeoPoint(pLat, pLon), osmIcon(pr.optString("osm_value")), dist))
                }
            } catch (_: Exception) {}
        }

        // 1) Photon: сначала только рядом (русский и украинский вариант), и только если пусто, по всей Украине
        photon(qs[0], localBox)
        if (items.size < 3 && qs.size > 1) photon(qs[1], localBox)
        if (items.isEmpty()) {
            photon(qs[0], uaBox)
            if (items.isEmpty() && qs.size > 1) photon(qs[1], uaBox)
        }

        // 2) Nominatim лучше находит дома по адресу: сначала строго рядом (bounded), потом по Украине
        if (items.size < 3 || full) {
            val variants = if (full || items.size < 2) qs else listOf(qs[0])
            val vb = "${bLon - 0.6},${bLat + 0.4},${bLon + 0.6},${bLat - 0.4}"          // left,top,right,bottom
            for (pass in 0..1) {
                for ((vi, v) in variants.withIndex()) {
                    try {
                        if (vi > 0 || pass > 0) Thread.sleep(1100)
                        val bnd = if (pass == 0) "&bounded=1" else ""
                        val r = JSONArray(httpGet("https://nominatim.openstreetmap.org/search?format=jsonv2&addressdetails=1&limit=8&countrycodes=ua&accept-language=uk,ru&viewbox=$vb$bnd&q=" + URLEncoder.encode(v, "UTF-8")))
                        for (i in 0 until r.length()) {
                            val o = r.getJSONObject(i)
                            val pLat = o.getString("lat").toDouble(); val pLon = o.getString("lon").toDouble()
                            if (!isInUkraine(pLat, pLon)) continue
                            val ad = o.optJSONObject("address")
                            val road = ad?.optString("road", "") ?: ""
                            val hn = ad?.optString("house_number", "") ?: ""
                            val nm = o.optString("name", "")
                            val line = listOf(road, hn).filter { it.isNotBlank() }.joinToString(" ")
                            val title = if (nm.isNotBlank()) nm else line.ifBlank { o.optString("display_name").substringBefore(",") }
                            val city = ad?.let { it.optString("city").ifBlank { it.optString("town") }.ifBlank { it.optString("village") } } ?: ""
                            val st = ad?.optString("state", "") ?: ""
                            val sub = listOf(if (nm.isNotBlank()) line else "", city, st).filter { it.isNotBlank() && it != title }.distinct().joinToString(", ")
                            val dist = if (userUa) fastDist(lat, lon, pLat, pLon) else -1.0
                            items.add(Sug(title, sub, GeoPoint(pLat, pLon), "📍", dist))
                        }
                    } catch (_: Exception) {}
                }
                if (items.isNotEmpty()) break     // нашли рядом: далёкие города не подмешиваем
            }
        }
        if (items.isEmpty()) throw Exception("empty")

        // 3) Порядок: сначала те, где есть номер дома из запроса, дальше по расстоянию от тебя
        val num = Regex("\\d+").find(q)?.value
        fun score(x: Sug) = if (num != null && (x.title + " " + x.sub).contains(num)) 0 else 1
        return items.distinctBy { "${(it.p.latitude * 5000).toInt()}|${(it.p.longitude * 5000).toInt()}" }
            .sortedWith(compareBy({ score(it) }, { fastDist(bLat, bLon, it.p.latitude, it.p.longitude) }))
            .take(limit)
    }

    private fun searchAll(q: String, limit: Int, bLat: Double, bLon: Double): List<Sug> {
        val near = try { nearby(q, limit, bLat, bLon) } catch (_: Exception) { emptyList() }
        return if (near.isNotEmpty()) near else geocode(q, limit, bLat, bLon)
    }

    // ---- недавние ----
    private fun loadRecents(): List<Sug> {
        val out = ArrayList<Sug>()
        try {
            val arr = JSONArray(getSharedPreferences("app", MODE_PRIVATE).getString("recent", "[]"))
            for (i in 0 until arr.length()) {
                val o = arr.getJSONObject(i)
                val pt = GeoPoint(o.getDouble("la"), o.getDouble("lo"))
                out.add(Sug(o.getString("t"), o.optString("s"), pt, "🕒", if (hasPos) fastDist(lat, lon, pt.latitude, pt.longitude) else -1.0))
            }
        } catch (_: Exception) {}
        return out
    }

    private fun saveRecent(title: String, sub: String, p: GeoPoint) {
        val cur = loadRecents().filter { it.title != title }
        val arr = JSONArray()
        arr.put(JSONObject().put("t", title).put("s", sub).put("la", p.latitude).put("lo", p.longitude))
        for (r in cur.take(7)) arr.put(JSONObject().put("t", r.title).put("s", r.sub).put("la", r.p.latitude).put("lo", r.p.longitude))
        getSharedPreferences("app", MODE_PRIVATE).edit().putString("recent", arr.toString()).apply()
    }

    private fun showRecents() {
        sugReq++
        renderIdle(8)
    }

    // «Покой»: Дом/Работа, категории и последние места
    private fun renderIdle(max: Int = 3) {
        resultsMode = false
        sugBox.removeAllViews()
        shortcutsRow.visibility = View.VISIBLE; catRow.visibility = View.VISIBLE
        val r = loadRecents().take(max).map { Sug(it.title, if (it.dist >= 0) fmtDist(it.dist) else it.sub, it.p, it.icon, -1.0) }
        if (r.isEmpty()) { sugCard.visibility = View.GONE; return }
        addRows(r, "", "Недавние")
        sugCard.visibility = View.VISIBLE; sugCard.alpha = 1f
    }

    private fun setSheetExpanded(exp: Boolean) {
        sheetExpanded = exp
        sheetBody.visibility = if (exp) View.VISIBLE else View.GONE
    }

    private fun applyBottomInset() {
        bottomCol.setPadding(0, 0, 0, insetBottom)
        sheetInner.setPadding(dp(16), dp(8), dp(16), 0)
    }

    // ---- Дом / Работа ----
    private fun loadSlot(slot: String): Sug? {
        val js = getSharedPreferences("app", MODE_PRIVATE).getString("slot_$slot", null) ?: return null
        return try {
            val o = JSONObject(js)
            Sug(o.getString("t"), o.optString("s"), GeoPoint(o.getDouble("la"), o.getDouble("lo")), if (slot == "home") "🏠" else "💼", -1.0)
        } catch (_: Exception) { null }
    }

    private fun saveSlot(slot: String, title: String, sub: String, p: GeoPoint) {
        val o = JSONObject().put("t", title).put("s", sub).put("la", p.latitude).put("lo", p.longitude)
        getSharedPreferences("app", MODE_PRIVATE).edit().putString("slot_$slot", o.toString()).apply()
    }

    private fun refreshShortcuts() {
        tvHomeSub.text = loadSlot("home")?.title ?: "Задать адрес"
        tvWorkSub.text = loadSlot("work")?.title ?: "Задать адрес"
    }

    private fun onSlotClick(slot: String) {
        val sl = loadSlot(slot)
        if (sl != null) pickSuggestion(sl.title, sl.sub, sl.p) else editSlot(slot)
    }

    private fun editSlot(slot: String) {
        val name = if (slot == "home") "Дом" else "Работа"
        val items = ArrayList<String>()
        items.add("Моё местоположение"); items.add("Найти адрес")
        if (loadSlot(slot) != null) items.add("Удалить")
        AlertDialog.Builder(this).setTitle(name).setItems(items.toTypedArray()) { _, i ->
            when (items[i]) {
                "Моё местоположение" -> {
                    if (!hasPos) Toast.makeText(this, "Позиция ещё неизвестна", Toast.LENGTH_SHORT).show()
                    else { saveSlot(slot, street.ifBlank { "Текущее место" }, "", GeoPoint(lat, lon)); refreshShortcuts() }
                }
                "Найти адрес" -> {
                    pendingSlot = slot
                    setSheetExpanded(true)
                    searchEt.setText(""); searchEt.requestFocus()
                    (getSystemService(INPUT_METHOD_SERVICE) as InputMethodManager).showSoftInput(searchEt, 0)
                    Toast.makeText(this, "Введите адрес и выберите из списка", Toast.LENGTH_LONG).show()
                }
                else -> {
                    getSharedPreferences("app", MODE_PRIVATE).edit().remove("slot_$slot").apply()
                    refreshShortcuts()
                }
            }
        }.show()
    }

    // ---- UI поиска ----
    private fun clearSearchFocus() {
        searchEt.isCursorVisible = false
        searchEt.clearFocus()
        rootView.requestFocus()
        (getSystemService(INPUT_METHOD_SERVICE) as InputMethodManager).hideSoftInputFromWindow(searchEt.windowToken, 0)
    }

    private fun quickSearch(label: String) {
        suppressSug = true; searchEt.setText(label); suppressSug = false
        search(label)
    }

    private fun hideSuggestions() { sugReq++; renderIdle() }

    private fun onQueryChanged(q: String) {
        sugRunnable?.let { ui.removeCallbacks(it) }
        if (suppressSug) return
        val t = q.trim()
        if (t.isEmpty()) { if (searchEt.hasFocus()) showRecents() else hideSuggestions(); return }
        if (t.length < 2) { hideSuggestions(); return }
        val r = Runnable { fetchSuggestions(t) }
        sugRunnable = r; ui.postDelayed(r, 300)
    }

    private fun fetchSuggestions(q: String) = runQuery(q, 6)

    private fun runQuery(q: String, limit: Int) {
        val id = ++sugReq
        if (!resultsMode) showMessage("🔎  Ищу…")
        val bias = biasPoint()
        netPool.execute {
            try {
                val res = searchAll(q, limit, bias.first, bias.second)
                runOnUiThread { if (id == sugReq) showSuggestions(res, q, null) }
            } catch (e: Exception) {
                val msg = if (e.message == "empty") "😕  Ничего не найдено по «$q»" else "📡  Нет соединения"
                runOnUiThread { if (id == sugReq) showMessage(msg) }
            }
        }
    }

    private fun showMessage(text: String) {
        resultsMode = true
        setSheetExpanded(true)
        sugBox.removeAllViews()
        sugBox.addView(TextView(this).apply {
            this.text = text; textSize = 14f; alpha = .8f; setTextColor(Color.WHITE)
            setPadding(dp(6), dp(16), dp(6), dp(16))
        })
        shortcutsRow.visibility = View.GONE; catRow.visibility = View.GONE
        sugCard.visibility = View.VISIBLE; sugCard.alpha = 1f
    }

    private fun addRows(items: List<Sug>, q: String, header: String?) {
        if (header != null) {
            sugBox.addView(TextView(this).apply {
                text = header; textSize = 15f; setTypeface(typeface, Typeface.BOLD); alpha = .6f; setTextColor(Color.WHITE)
                setPadding(dp(4), dp(10), dp(4), dp(4))
            })
        }
        for ((i, sg) in items.withIndex()) {
            if (i > 0) {
                sugBox.addView(View(this).apply { setBackgroundColor(0x22FFFFFF) },
                    LinearLayout.LayoutParams(-1, 1).apply { leftMargin = dp(58) })
            }
            sugBox.addView(sugRow(sg, q))
        }
    }

    private fun showSuggestions(items: List<Sug>, q: String, header: String?) {
        if (items.isEmpty()) { showMessage("😕  Ничего не найдено" + if (q.isNotBlank()) " по «$q»" else ""); return }
        resultsMode = true
        setSheetExpanded(true)
        sugBox.removeAllViews()
        addRows(items, q, header)
        shortcutsRow.visibility = View.GONE; catRow.visibility = View.GONE
        sugCard.visibility = View.VISIBLE; sugCard.alpha = 1f
    }

    private fun sugRow(sg: Sug, q: String): View {
        val ic = TextView(this).apply {
            text = sg.icon; textSize = 17f; gravity = Gravity.CENTER
            background = GradientDrawable().apply { shape = GradientDrawable.OVAL; setColor(0x33FFFFFF) }
        }
        val title = TextView(this).apply {
            val sp = android.text.SpannableString(sg.title)
            val qt = q.trim()
            val qi = if (qt.length >= 2) sg.title.lowercase().indexOf(qt.lowercase()) else -1
            if (qi >= 0 && qi + qt.length <= sg.title.length) {
                sp.setSpan(android.text.style.StyleSpan(Typeface.BOLD), qi, qi + qt.length, 0)
                sp.setSpan(android.text.style.ForegroundColorSpan(0xFF60A5FA.toInt()), qi, qi + qt.length, 0)
            }
            text = sp; textSize = 16f; maxLines = 1; ellipsize = android.text.TextUtils.TruncateAt.END
            setTextColor(Color.WHITE)
        }
        val col = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            addView(title)
            if (sg.sub.isNotBlank()) addView(TextView(this@MainActivity).apply {
                text = sg.sub; textSize = 12f; alpha = .65f; maxLines = 1
                ellipsize = android.text.TextUtils.TruncateAt.END; setTextColor(Color.WHITE)
            })
        }
        val row = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL; gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(2), dp(10), dp(4), dp(10))
            addView(ic, LinearLayout.LayoutParams(dp(40), dp(40)))
            addView(col, LinearLayout.LayoutParams(0, -2, 1f).apply { leftMargin = dp(12); rightMargin = dp(8) })
            if (sg.dist >= 0) addView(TextView(this@MainActivity).apply {
                text = fmtDist(sg.dist); textSize = 12f; alpha = .7f; setTextColor(Color.WHITE)
            })
            setOnClickListener { pickSuggestion(sg.title, sg.sub, sg.p) }
        }
        val tvv = android.util.TypedValue()
        if (theme.resolveAttribute(android.R.attr.selectableItemBackground, tvv, true)) row.setBackgroundResource(tvv.resourceId)
        return row
    }

    private fun pickSuggestion(title: String, sub: String, p: GeoPoint) {
        pendingSlot?.let { slot ->
            pendingSlot = null
            suppressSug = true; searchEt.setText(""); suppressSug = false
            saveSlot(slot, title, sub, p); refreshShortcuts()
            hideSuggestions(); clearSearchFocus()
            Toast.makeText(this, if (slot == "home") "Дом сохранён" else "Работа сохранена", Toast.LENGTH_SHORT).show()
            return
        }
        suppressSug = true
        searchEt.setText(title)
        suppressSug = false; hideSuggestions(); clearSearchFocus()
        setSheetExpanded(false)
        saveRecent(title, sub, p)
        destMarker?.let { mapView.overlays.remove(it) }
        val brandIcon = getStoreBrandIcon(title, isGroceryFallback = false)
        val isBrand = brandIcon != pinBitmap()
        destMarker = Marker(mapView).apply {
            position = p
            icon = brandIcon
            setAnchor(Marker.ANCHOR_CENTER, if (isBrand) Marker.ANCHOR_CENTER else Marker.ANCHOR_BOTTOM)
        }
        mapView.overlays.add(destMarker)
        val dTxt = if (hasPos) fmtDist(fastDist(lat, lon, p.latitude, p.longitude)) else ""
        tvPlaceTitle.text = title
        tvPlaceSub.text = listOf(dTxt, sub).filter { it.isNotBlank() }.joinToString(" · ").ifBlank { "Выбранный объект" }
        placeCard.visibility = View.VISIBLE; pendingPoint = p
        follow = false; mapView.mapOrientation = 0f; applyRotation()
        if (mapView.zoomLevelDouble < 14.0) mapView.controller.setZoom(15.5)
        mapView.controller.animateTo(p)
    }

    // Enter / кнопка поиска: показываем список вариантов, ничего не выбираем сами
    private fun search(q: String) {
        if (q.isBlank()) return
        sugRunnable?.let { ui.removeCallbacks(it) }
        clearSearchFocus()
        runQuery(q.trim(), 10)
    }

    private fun updateStreet() {
        val now = System.currentTimeMillis()
        val interval = if (liteMode) 8000L else 4500L
        if (roadNameFresh) return
        if (!hasPos || geoBusy || now - lastGeoMs < interval || distM(lat, lon, lastGeoLat, lastGeoLon) < 90) return
        geoBusy = true; lastGeoMs = now; lastGeoLat = lat; lastGeoLon = lon
        val la = lat; val lo = lon
        netPool.execute {
            try {
                val ad = JSONObject(httpGet("https://nominatim.openstreetmap.org/reverse?format=json&zoom=18&accept-language=uk&lat=$la&lon=$lo"))
                    .optJSONObject("address")
                val name = listOf(ad?.optString("road") ?: "", ad?.optString("house_number") ?: "").filter { it.isNotBlank() }.joinToString(", ")
                runOnUiThread { if (name.isNotBlank()) { street = name; tvStreet.text = name } }
            } catch (_: Exception) {} finally { geoBusy = false }
        }
    }

    private fun pushCarState(kmh: Double) {
        NavState.hasPos = hasPos; NavState.lat = lat; NavState.lon = lon; NavState.heading = headingDeg
        NavState.speedKmh = kmh; NavState.street = street; NavState.track = trackPts; NavState.route = routePts
        NavState.navigating = steps.isNotEmpty(); NavState.notifyChanged()
    }

    private fun say(t: String) { if (ttsReady && voiceOn) tts?.speak(t, TextToSpeech.QUEUE_FLUSH, null, "nav") }

    private fun distM(a: Double, b: Double, c: Double, d: Double): Double {
        val r = FloatArray(1); Location.distanceBetween(a, b, c, d, r); return r[0].toDouble()
    }

    private fun fmtDist(d: Double) = if (d >= 1000) "%.1f км".format(d / 1000) else "${(d / 10).toInt() * 10} м"

    private fun decode(s: String): List<GeoPoint> {
        val out = ArrayList<GeoPoint>(); var i = 0; var la = 0; var lo = 0
        while (i < s.length) {
            var b: Int; var sh = 0; var r = 0
            do { b = s[i++].code - 63; r = r or ((b and 31) shl sh); sh += 5 } while (b >= 32)
            la += if ((r and 1) != 0) (r shr 1).inv() else (r shr 1)
            sh = 0; r = 0
            do { b = s[i++].code - 63; r = r or ((b and 31) shl sh); sh += 5 } while (b >= 32)
            lo += if ((r and 1) != 0) (r shr 1).inv() else (r shr 1)
            out.add(GeoPoint(la / 1e5, lo / 1e5))
        }
        return out
    }

    private fun ruInstr(type: String, mod: String, name: String, exit: Int): String {
        val on = if (name.isNotBlank()) " на $name" else ""
        val dir = when (mod) {
            "left" -> "Поверните налево"; "right" -> "Поверните направо"
            "slight left" -> "Возьмите левее"; "slight right" -> "Возьмите правее"
            "sharp left" -> "Резко поверните налево"; "sharp right" -> "Резко поверните направо"
            "uturn" -> "Развернитесь"
            else -> "Продолжайте движение прямо"
        }
        return when (type) {
            "depart" -> "Начните движение$on"; "arrive" -> "Вы прибыли"
            "roundabout", "rotary" -> "На круге " + (if (exit > 0) "$exit съезд" else "съезд") + on
            else -> dir + on
        }
    }

    private fun startRoute(dest: GeoPoint) {
        if (!hasPos) { Toast.makeText(this, "Позиция ещё неизвестна", Toast.LENGTH_SHORT).show(); return }
        destGeo = dest
        rerouteBusy = false
        routeGen++
        requestRoute(true, routeGen)
    }

    private fun requestRoute(first: Boolean, gen: Int) {
        val dest = destGeo ?: return
        if (rerouteBusy && !first) return
        rerouteBusy = true
        lastRerouteMs = System.currentTimeMillis()
        val startLat = lat
        val startLon = lon
        val brg = headingDeg.toInt().coerceIn(0, 359)
        val bearingParam = if (gpsSpeed > 2.0 || obdKmh > 7.0) "&bearings=$brg,45;" else ""
        val url = "https://router.project-osrm.org/route/v1/driving/$startLon,$startLat;${dest.longitude},${dest.latitude}?overview=false&steps=true&geometries=polyline$bearingParam"

        netPool.execute {
            try {
                val j = JSONObject(httpGet(url))
                if (j.getString("code") != "Ok") throw Exception("OSRM Error")
                val route = j.getJSONArray("routes").getJSONObject(0)
                val js = route.getJSONArray("legs").getJSONObject(0).getJSONArray("steps")
                val newSteps = ArrayList<Step>()
                val pts = ArrayList<GeoPoint>()
                for (i in 0 until js.length()) {
                    val s = js.getJSONObject(i)
                    val man = s.getJSONObject("maneuver")
                    val g = decode(s.getString("geometry"))
                    pts.addAll(g)
                    val ml = man.getJSONArray("location")
                    val end = g.lastOrNull() ?: GeoPoint(ml.getDouble(1), ml.getDouble(0))
                    val instr = ruInstr(man.getString("type"), man.optString("modifier", ""), s.optString("name", ""), man.optInt("exit", 0))
                    newSteps.add(Step(instr, end.latitude, end.longitude, g, man.getString("type"), man.optString("modifier", "")))
                }
                val total = route.getDouble("distance")
                runOnUiThread {
                    rerouteBusy = false
                    if (gen == routeGen && destGeo != null) {
                        applyRoute(newSteps, pts, first, total)
                    }
                }
            } catch (_: Exception) {
                runOnUiThread { rerouteBusy = false }
            }
        }
    }

    private fun applyRoute(newSteps: ArrayList<Step>, pts: ArrayList<GeoPoint>, first: Boolean, total: Double) {
        if (newSteps.isEmpty()) return
        steps.clear()
        steps.addAll(newSteps)
        stepIdx = 0
        routePts = pts
        offCount = 0
        setRouteLine(pts)
        navCard.visibility = View.VISIBLE; sheet.visibility = View.GONE; applyBottomInset()
        mapView.invalidate()

        val start = if (steps.size > 1 && steps[0].text.startsWith("Начните") && distM(lat, lon, steps[0].endLat, steps[0].endLon) < 25) {
            stepIdx = 1
            steps[1].text
        } else {
            steps[0].text
        }

        if (first) {
            follow = true; firstFollow = true
            say("Маршрут построен, ${fmtDist(total)}. $start")
        } else {
            say("Маршрут перестроен. $start")
        }
    }

    private fun stopRoute(cancelSpeech: Boolean = true) {
        routeGen++
        rerouteBusy = false
        steps.clear(); routePts = ArrayList(); setRouteLine(ArrayList())
        navNextDist = 1e9; lastNavDist = ""; lastNavWhat = ""
        navCard.visibility = View.GONE; destGeo = null; sheet.visibility = View.VISIBLE; applyBottomInset()
        destMarker?.let { mapView.overlays.remove(it) }; destMarker = null
        if (cancelSpeech) tts?.stop()
        mapView.invalidate()
    }

    private fun distToSegment(pLat: Double, pLon: Double, a: GeoPoint, b: GeoPoint): Double {
        val kx = cos(Math.toRadians(pLat)) * 111320.0
        val ky = 110540.0
        val ax = (a.longitude - pLon) * kx; val ay = (a.latitude - pLat) * ky
        val bx = (b.longitude - pLon) * kx; val by = (b.latitude - pLat) * ky
        val dx = bx - ax; val dy = by - ay; val l2 = dx * dx + dy * dy
        val t = if (l2 == 0.0) 0.0 else (-(ax * dx + ay * dy) / l2).coerceIn(0.0, 1.0)
        return sqrt((ax + t * dx).let { it * it } + (ay + t * dy).let { it * it })
    }

    private fun distToRouteWithIndex(): Pair<Double, Int> {
        if (routePts.size < 2) return 0.0 to 0
        var best = Double.MAX_VALUE
        var bestIdx = 0
        for (i in 0 until routePts.size - 1) {
            val d = distToSegment(lat, lon, routePts[i], routePts[i + 1])
            if (d < best) {
                best = d
                bestIdx = i
            }
        }
        return best to bestIdx
    }

    private fun navUpdate() {
        if (steps.isEmpty() || !hasPos) return
        navTick++

        while (stepIdx < steps.size - 1) {
            val cur = steps[stepIdx]
            val dToEnd = distM(lat, lon, cur.endLat, cur.endLon)
            if (dToEnd < 28.0) {
                stepIdx++
            } else {
                val next = steps[stepIdx + 1]
                val dToNext = distM(lat, lon, next.endLat, next.endLon)
                if (dToNext + 20.0 < dToEnd && dToEnd > 45.0) {
                    stepIdx++
                } else {
                    break
                }
            }
        }

        val cur = steps[stepIdx]
        val d = distM(lat, lon, cur.endLat, cur.endLon)
        val last = stepIdx == steps.size - 1
        val what = if (last) "Вы прибыли" else steps[stepIdx + 1].text.ifBlank { "Прямо" }

        if (!last) {
            if (d < 500 && !cur.s500) { cur.s500 = true; if (d > 300) say("Через 500 метров. $what") }
            if (d < 200 && !cur.s200) { cur.s200 = true; if (d > 100) say("Через ${((d / 50).toInt() * 50).coerceAtLeast(50)} метров. $what") }
            if (d < 60 && !cur.sNow) { cur.sNow = true; say(what) }
        } else if (d < 28) {
            say("Вы прибыли")
            stopRoute(false)
            return
        }

        navNextDist = d
        val dStr = fmtDist(d)
        if (dStr != lastNavDist) { lastNavDist = dStr; tvNavDist.text = dStr }
        if (what != lastNavWhat) {
            lastNavWhat = what; tvNav.text = what
            if (last) navIcon.set("arrive", "") else { val nx = steps[stepIdx + 1]; navIcon.set(nx.mType, nx.mMod) }
        }

        val checkMod = if (liteMode) 4 else 3
        if (navTick % checkMod == 0 && !rerouteBusy) {
            val (off, nearestIdx) = distToRouteWithIndex()
            if (nearestIdx > 2 && nearestIdx < routePts.size - 2) {
                val trimmed = ArrayList<GeoPoint>(routePts.size - nearestIdx + 1)
                trimmed.add(GeoPoint(lat, lon))
                trimmed.addAll(routePts.subList(nearestIdx + 1, routePts.size))
                routePts = trimmed
                setRouteLine(routePts)
            }

            val gpsFresh = System.currentTimeMillis() - gpsMs < 5000
            val threshold = if (gpsFresh) maxOf(45.0, gpsAcc * 1.6) else maxOf(80.0, errM * 1.5)

            if (off > threshold) {
                offCount++
            } else {
                offCount = 0
            }

            if (offCount >= 3 && System.currentTimeMillis() - lastRerouteMs > 6000) {
                offCount = 0
                lastNavWhat = ""; tvNavDist.text = "…"; tvNav.text = "Перестроение маршрута…"
                say("Маршрут перестраивается")
                requestRoute(false, routeGen)
            }
        }
    }

    private fun downloadArea() {
        val bb = mapView.boundingBox
        val cm = CacheManager(mapView)
        val maxZ = if (liteMode) 15 else 16
        val n = cm.possibleTilesInArea(bb, 13, maxZ)
        if (n > 1500) { Toast.makeText(this, "Район слишком большой.", Toast.LENGTH_SHORT).show(); return }
        cm.downloadAreaAsync(this, bb, 13, maxZ)
    }

    private fun pickDevice() {
        if (Build.VERSION.SDK_INT >= 31 && ContextCompat.checkSelfPermission(this, Manifest.permission.BLUETOOTH_CONNECT) != PackageManager.PERMISSION_GRANTED) {
            ActivityCompat.requestPermissions(this, arrayOf(Manifest.permission.BLUETOOTH_CONNECT), 2); return
        }
        val btMgr = getSystemService(BLUETOOTH_SERVICE) as? BluetoothManager
        @SuppressLint("MissingPermission")
        val bonded = btMgr?.adapter?.bondedDevices?.toList().orEmpty()
        if (bonded.isEmpty()) { Toast.makeText(this, "Спарть ELM327 в настройках Bluetooth", Toast.LENGTH_SHORT).show(); return }
        @SuppressLint("MissingPermission")
        val names = bonded.map { "${it.name}\n${it.address}" }.toTypedArray()
        AlertDialog.Builder(this).setTitle("Выбери ELM327").setItems(names) { _, i -> connect(bonded[i]) }.show()
    }

    override fun onRequestPermissionsResult(c: Int, p: Array<out String>, g: IntArray) {
        super.onRequestPermissionsResult(c, p, g)
        if (c == 1) { if (hasLocPerm()) checkLocation() else showPermDenied(); return }
        if (g.firstOrNull() != PackageManager.PERMISSION_GRANTED) return
        if (c == 2) pickDevice()
    }

    @SuppressLint("MissingPermission")
    private fun connect(dev: BluetoothDevice) {
        obdThread?.interrupt(); obdState = 1
        obdThread = Thread {
            try {
                val sock = dev.createRfcommSocketToServiceRecord(UUID.fromString("00001101-0000-1000-8000-00805F9B34FB"))
                sock.connect()
                val inp = sock.inputStream; val out = sock.outputStream
                fun cmd(c: String): String {
                    out.write((c + "\r").toByteArray()); out.flush()
                    val sb = StringBuilder()
                    while (true) { val b = inp.read(); if (b < 0 || b == '>'.code) break; sb.append(b.toChar()) }
                    return sb.toString()
                }
                cmd("ATZ"); cmd("ATE0"); cmd("ATL0"); cmd("ATS0"); cmd("ATSP0"); obdState = 2

                while (!Thread.currentThread().isInterrupted) {
                    val rSpeed = cmd("010D").replace(" ", "").replace("\r", "").replace("\n", "")
                    val idxSpd = rSpeed.indexOf("410D")
                    if (idxSpd >= 0 && rSpeed.length >= idxSpd + 6) {
                        obdKmh = rSpeed.substring(idxSpd + 4, idxSpd + 6).toInt(16).toDouble()
                        lastObdMs = System.currentTimeMillis()
                    }

                    val rRpm = cmd("010C").replace(" ", "").replace("\r", "").replace("\n", "")
                    val idxRpm = rRpm.indexOf("410C")
                    if (idxRpm >= 0 && rRpm.length >= idxRpm + 8) {
                        val hex = rRpm.substring(idxRpm + 4, idxRpm + 8).take(4)
                        if (hex.length == 4) {
                            obdRpm = hex.toInt(16) / 4.0
                        }
                    }

                    val rTemp = cmd("0105").replace(" ", "").replace("\r", "").replace("\n", "")
                    val idxTemp = rTemp.indexOf("4105")
                    if (idxTemp >= 0 && rTemp.length >= idxTemp + 6) {
                        val t = rTemp.substring(idxTemp + 4, idxTemp + 6).toInt(16) - 40
                        obdTemp = t
                        if (t > tempAlertLimit) {
                            say("Внимание, температура двигателя повышенная, $t градусов")
                        }
                    }

                    Thread.sleep(if (liteMode) 350L else 200L)
                }
                sock.close()
            } catch (_: Exception) { obdState = 3 }
        }.also { t -> t.start() }
    }

    override fun onResume() {
        super.onResume(); mapView.onResume(); checkLocation()
        lastFrameNs = 0L
        Choreographer.getInstance().postFrameCallback(frameCb)
        val sensorRate = if (liteMode) SensorManager.SENSOR_DELAY_UI else SensorManager.SENSOR_DELAY_GAME
        sm.getDefaultSensor(Sensor.TYPE_ROTATION_VECTOR)?.let { sm.registerListener(this, it, sensorRate) }
    }
    override fun onPause() { super.onPause(); mapView.onPause(); Choreographer.getInstance().removeFrameCallback(frameCb) }
    override fun onStop() { super.onStop(); permAsked = false }
    override fun onDestroy() {
        super.onDestroy(); sm.unregisterListener(this)
        try { unregisterReceiver(dlReceiver) } catch (_: Exception) {}
        try { lm.removeUpdates(locListener) } catch (_: Exception) {}
        obdThread?.interrupt(); netPool.shutdownNow(); ui.removeCallbacksAndMessages(null); tts?.shutdown(); mapView.onDetach()
    }
}
