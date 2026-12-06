package com.example.deadmap

import android.Manifest
import android.annotation.SuppressLint
import android.app.AlertDialog
import android.bluetooth.BluetoothDevice
import android.bluetooth.BluetoothManager
import android.content.Intent
import android.content.pm.PackageManager
import android.net.Uri
import android.provider.Settings
import androidx.core.location.LocationManagerCompat
import android.graphics.Bitmap
import android.graphics.Canvas
import android.graphics.Color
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
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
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
import android.widget.ScrollView
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.TextView
import android.widget.Toast
import androidx.appcompat.app.AppCompatActivity
import androidx.appcompat.widget.SwitchCompat
import androidx.core.app.ActivityCompat
import androidx.core.content.ContextCompat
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
import org.osmdroid.util.MapTileIndex
import org.osmdroid.util.GeoPoint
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
    private val trackPts = ArrayList<GeoPoint>()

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

    private var srcIdx = 1
    private var activeSrc = 1
    private var satellite = false
    private var labelsOn = true
    private var voiceOn = true
    private var rotateOn = true
    private var nightMode = true
    private var rebRadarOn = true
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
    private var geoBusy = false
    private var lastGeoMs = 0L
    private var lastGeoLat = 0.0
    private var lastGeoLon = 0.0

    private class Step(val text: String, val endLat: Double, val endLon: Double) {
        var s500 = false; var s200 = false; var sNow = false
    }
    private val steps = ArrayList<Step>()
    private var stepIdx = 0
    private var routePts = ArrayList<GeoPoint>()
    private var destGeo: GeoPoint? = null
    private var offCount = 0
    private var lastRerouteMs = 0L
    private var navTick = 0
    private var tts: TextToSpeech? = null
    private var ttsReady = false

    private lateinit var sugBox: LinearLayout
    private lateinit var sugCard: MaterialCardView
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

    private fun dp(v: Int) = (v * resources.displayMetrics.density).toInt()
    private fun norm180(a: Double): Double { var x = a % 360; if (x > 180) x -= 360; if (x < -180) x += 360; return x }
    private fun norm360(a: Double) = ((a % 360) + 360) % 360

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        org.osmdroid.config.Configuration.getInstance().apply {
            load(applicationContext, getSharedPreferences("osm", MODE_PRIVATE))
            userAgentValue = "SteepRapMap/1.0"
        }
        sm = getSystemService(SENSOR_SERVICE) as SensorManager
        lm = getSystemService(LOCATION_SERVICE) as LocationManager
        NavState.cancelRequest = { stopRoute() }
        tts = TextToSpeech(this) { st ->
            if (st == TextToSpeech.SUCCESS) { tts?.language = java.util.Locale("ru"); ttsReady = true }
        }

        val prefs = getSharedPreferences("app", MODE_PRIVATE)
        srcIdx = prefs.getInt("src", 1).coerceIn(0, 3)
        satellite = prefs.getBoolean("sat", false)
        labelsOn = prefs.getBoolean("labels", true)
        voiceOn = prefs.getBoolean("voice", true)
        rotateOn = prefs.getBoolean("rotate", true)
        nightMode = prefs.getBoolean("night", true)
        rebRadarOn = prefs.getBoolean("reb_radar", true)

        showDashWidget = prefs.getBoolean("dash_widget", true)
        showSpeedometer = prefs.getBoolean("dash_speed", true)
        showRpmMeter = prefs.getBoolean("dash_rpm", true)
        showTempMeter = prefs.getBoolean("dash_temp", true)
        tempAlertLimit = prefs.getInt("dash_limit", 105)

        mapView = MapView(this).apply {
            setTileSource(tileSources()[srcIdx].second)
            setMultiTouchControls(true)
            isTilesScaledToDpi = true
            controller.setZoom(4.0)
            controller.setCenter(GeoPoint(50.0, 20.0))
        }
        applyNightMode()

        mapView.setOnTouchListener { _, ev ->
            if (ev.action == MotionEvent.ACTION_MOVE && follow) { follow = false; mapView.mapOrientation = 0f; applyRotation() }
            false
        }
        buildUi()
        setupOverlays()
        applySource()
        updateDashVisibility()

        lastTick = System.currentTimeMillis()
        tick.run()
    }

    private fun applyNightMode() {
        if (nightMode) {
            // Ночной режим: глубокая синяя инверсия тайлов под стиль CarPlay
            mapView.overlayManager.tilesOverlay.setColorFilter(TilesOverlay.INVERT_COLORS)
        } else {
            mapView.overlayManager.tilesOverlay.setColorFilter(null)
        }
        mapView.invalidate()
    }

    private fun updateDashVisibility() {
        dashCard.visibility = if (showDashWidget) View.VISIBLE else View.GONE
        spdCol.visibility = if (showSpeedometer) View.VISIBLE else View.GONE
        obdCol.visibility = if (showRpmMeter || showTempMeter) View.VISIBLE else View.GONE
        tvRpm.visibility = if (showRpmMeter) View.VISIBLE else View.GONE
        tvTemp.visibility = if (showTempMeter) View.VISIBLE else View.GONE
    }

    private fun showMapTypeDialog() {
        val items = arrayOf("Google-схема (OSM-DE)", "Спутник Esri", "Спутник + улицы", "Топографическая")
        val cur = when { satellite && labelsOn -> 2; satellite -> 1; srcIdx == 3 -> 3; else -> 0 }
        AlertDialog.Builder(this).setTitle("Стиль карты").setSingleChoiceItems(items, cur) { d, i ->
            when (i) {
                0 -> { satellite = false; srcIdx = 1 }
                1 -> { satellite = true; labelsOn = false }
                2 -> { satellite = true; labelsOn = true }
                3 -> { satellite = false; srcIdx = 3 }
            }
            getSharedPreferences("app", MODE_PRIVATE).edit()
                .putBoolean("sat", satellite).putBoolean("labels", labelsOn).putInt("src", srcIdx).apply()
            applySource(); d.dismiss()
        }.show()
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

        box.addView(head("ДИСПЛЕЙ И ТЕМА"))
        box.addView(sw("Ночной режим (Темный вектор)", nightMode) {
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
        }
    )

    private fun setActive() {
        val t = tileSources()[srcIdx]
        mapView.setTileSource(t.second)
        tvMap.text = "Карта: ${t.first}"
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
        if (satellite) { mapView.setTileSource(satSource()); tvMap.text = "Карта: Спутник"; setLabels(labelsOn); return }
        setLabels(false)
        activeSrc = srcIdx; setActive()
    }

    private fun chip() = TextView(this).apply {
        textSize = 12f; setTypeface(typeface, Typeface.BOLD)
        setPadding(dp(12), dp(6), dp(12), dp(6))
        background = GradientDrawable().apply { cornerRadius = dp(16).toFloat(); setColor(0xF2FFFFFF.toInt()) }
        elevation = dp(3).toFloat()
    }

    private fun buildUi() {
        WindowCompat.setDecorFitsSystemWindows(window, false)
        window.statusBarColor = Color.TRANSPARENT

        val root = FrameLayout(this)
        root.addView(mapView, FrameLayout.LayoutParams(-1, -1))

        searchEt = EditText(this).apply {
            hint = "АТБ, аптеки, банкоматы, адреса…"
            setSingleLine(); background = null; textSize = 16f
            imeOptions = EditorInfo.IME_ACTION_SEARCH
            setPadding(dp(22), dp(15), dp(22), dp(15))
            setOnEditorActionListener { _, id, _ ->
                if (id == EditorInfo.IME_ACTION_SEARCH) { search(text.toString()); true } else false
            }
        }
        val gear = TextView(this).apply {
            text = "⚙"; textSize = 22f; gravity = Gravity.CENTER; contentDescription = "Настройки"
            setPadding(dp(14), dp(8), dp(18), dp(8)); setOnClickListener { showSettings() }
        }
        val searchRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL; gravity = Gravity.CENTER_VERTICAL
            addView(searchEt, LinearLayout.LayoutParams(0, -2, 1f)); addView(gear, LinearLayout.LayoutParams(-2, -2))
        }
        val searchCard = MaterialCardView(this).apply {
            radius = dp(28).toFloat(); cardElevation = dp(6).toFloat(); addView(searchRow)
        }
        tvGps = chip(); tvObd = chip()
        tvMap = chip().apply {
            text = "Google-схема"; setTextColor(0xFF1A73E8.toInt())
            setOnClickListener { showMapTypeDialog() }
        }
        val chips = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            addView(tvGps); addView(tvObd, LinearLayout.LayoutParams(-2, -2).apply { leftMargin = dp(8) })
            addView(tvMap, LinearLayout.LayoutParams(-2, -2).apply { leftMargin = dp(8) })
        }
        tvNav = TextView(this).apply {
            textSize = 17f; setTypeface(typeface, Typeface.BOLD); setPadding(dp(20), dp(12), dp(20), dp(12))
        }
        navCard = MaterialCardView(this).apply {
            radius = dp(20).toFloat(); cardElevation = dp(6).toFloat(); visibility = View.GONE
            addView(tvNav); setOnClickListener { stopRoute() }
        }

        tvRebBanner = TextView(this).apply {
            text = "🛡️ ВНИМАНИЕ: ЗОНА РЭБ / СБОЙ GPS. ИДЕМ ПО ПРИБОРАМ"
            textSize = 13f; setTypeface(typeface, Typeface.BOLD); setTextColor(Color.WHITE)
            setPadding(dp(16), dp(10), dp(16), dp(10)); gravity = Gravity.CENTER
        }
        rebBannerCard = MaterialCardView(this).apply {
            radius = dp(16).toFloat(); cardElevation = dp(8).toFloat()
            setCardBackgroundColor(0xFFD93025.toInt()); visibility = View.GONE
            addView(tvRebBanner)
        }

        tvPlaceTitle = TextView(this).apply { textSize = 16f; setTypeface(typeface, Typeface.BOLD); maxLines = 1 }
        tvPlaceSub = TextView(this).apply { textSize = 13f; alpha = .7f; maxLines = 1 }
        btnRouteToPlace = MaterialButton(this).apply {
            text = "Маршрут"; setBackgroundColor(0xFF1A73E8.toInt()); setTextColor(Color.WHITE)
            setOnClickListener { pendingPoint?.let { startRoute(it); placeCard.visibility = View.GONE } }
        }
        val placeLayout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL; setPadding(dp(16), dp(14), dp(16), dp(14))
            addView(tvPlaceTitle); addView(tvPlaceSub, LinearLayout.LayoutParams(-1, -2).apply { setMargins(0, dp(2), 0, dp(10)) })
            addView(btnRouteToPlace, LinearLayout.LayoutParams(-1, -2))
        }
        placeCard = MaterialCardView(this).apply {
            radius = dp(16).toFloat(); cardElevation = dp(8).toFloat(); visibility = View.GONE
            addView(placeLayout)
        }

        sugBox = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL }
        sugCard = MaterialCardView(this).apply {
            radius = dp(20).toFloat(); cardElevation = dp(6).toFloat(); visibility = View.GONE; alpha = 0f
            addView(sugBox)
        }
        searchEt.addTextChangedListener(object : TextWatcher {
            override fun afterTextChanged(e: Editable?) { onQueryChanged(e?.toString() ?: "") }
            override fun beforeTextChanged(s: CharSequence?, st: Int, c: Int, a: Int) {}
            override fun onTextChanged(s: CharSequence?, st: Int, b: Int, c: Int) {}
        })

        val top = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            addView(searchCard, LinearLayout.LayoutParams(-1, -2).apply { setMargins(dp(16), dp(12), dp(16), dp(10)) })
            addView(rebBannerCard, LinearLayout.LayoutParams(-1, -2).apply { setMargins(dp(16), 0, dp(16), dp(8)) })
            addView(sugCard, LinearLayout.LayoutParams(-1, -2).apply { setMargins(dp(16), 0, dp(16), dp(10)) })
            addView(chips, LinearLayout.LayoutParams(-2, -2).apply { leftMargin = dp(20) })
            addView(navCard, LinearLayout.LayoutParams(-1, -2).apply { setMargins(dp(16), dp(10), dp(16), 0) })
        }
        root.addView(top, FrameLayout.LayoutParams(-1, -2, Gravity.TOP))

        tvSpeed = TextView(this).apply { textSize = 38f; setTypeface(typeface, Typeface.BOLD); text = "0"; setTextColor(0xFF1A73E8.toInt()) }
        val speedUnit = TextView(this).apply { text = "км/ч"; textSize = 11f; alpha = .6f }
        spdCol = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL; gravity = Gravity.CENTER; addView(tvSpeed); addView(speedUnit) }

        tvRpm = TextView(this).apply { text = "RPM: 0"; textSize = 11f; setTypeface(typeface, Typeface.BOLD) }
        tvTemp = TextView(this).apply { text = "Temp: --°C"; textSize = 11f; setTypeface(typeface, Typeface.BOLD) }
        obdCol = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL; gravity = Gravity.START; setPadding(dp(6), 0, 0, 0)
            addView(tvRpm); addView(tvTemp, LinearLayout.LayoutParams(-2, -2).apply { topMargin = dp(4) })
        }

        val dashLayout = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL; gravity = Gravity.CENTER_VERTICAL; setPadding(dp(10), dp(6), dp(12), dp(6))
            addView(spdCol); addView(obdCol, LinearLayout.LayoutParams(-2, -2).apply { leftMargin = dp(10) })
        }
        dashCard = MaterialCardView(this).apply {
            radius = dp(20).toFloat(); cardElevation = dp(6).toFloat(); addView(dashLayout)
        }

        tvInfo = TextView(this).apply { textSize = 12f; alpha = .75f }
        tvStreet = TextView(this).apply {
            textSize = 14f; setTypeface(typeface, Typeface.BOLD); maxLines = 1
            ellipsize = android.text.TextUtils.TruncateAt.END
        }
        val left = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL; addView(tvStreet); addView(tvInfo)
        }
        val obdBtn = MaterialButton(this).apply { text = "OBD"; setOnClickListener { pickDevice() } }
        val offBtn = MaterialButton(this).apply { text = "Офлайн"; setOnClickListener { downloadArea() } }
        val btns = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL; addView(obdBtn); addView(offBtn) }
        
        val panelRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL; gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(14), dp(8), dp(12), dp(10))
            addView(dashCard, LinearLayout.LayoutParams(-2, -2).apply { rightMargin = dp(10) })
            addView(left, LinearLayout.LayoutParams(0, -2, 1f)); addView(btns)
        }
        val panel = MaterialCardView(this).apply {
            radius = dp(24).toFloat(); cardElevation = dp(8).toFloat(); addView(panelRow)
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
            addView(panel, LinearLayout.LayoutParams(-1, -2).apply { setMargins(dp(12), 0, dp(12), dp(12)) })
        }
        root.addView(bottom, FrameLayout.LayoutParams(-1, -2, Gravity.BOTTOM))

        ViewCompat.setOnApplyWindowInsetsListener(root) { _, insets ->
            val s = insets.getInsets(WindowInsetsCompat.Type.systemBars())
            top.setPadding(0, s.top, 0, 0); bottom.setPadding(0, 0, 0, s.bottom)
            insets
        }
        setContentView(root)
    }

    private fun arrowBitmap(): BitmapDrawable {
        val s = dp(56)
        val bmp = Bitmap.createBitmap(s, s, Bitmap.Config.ARGB_8888)
        val c = Canvas(bmp)
        val path = Path().apply {
            moveTo(s / 2f, s * 0.06f); lineTo(s * 0.88f, s * 0.92f)
            lineTo(s / 2f, s * 0.72f); lineTo(s * 0.12f, s * 0.92f); close()
        }
        c.drawPath(path, Paint(Paint.ANTI_ALIAS_FLAG).apply { color = 0xFFFFC107.toInt() }) // Желтая стрелка как на фото
        c.drawPath(path, Paint(Paint.ANTI_ALIAS_FLAG).apply {
            style = Paint.Style.STROKE; color = Color.WHITE; strokeWidth = dp(3).toFloat(); strokeJoin = Paint.Join.ROUND
        })
        return BitmapDrawable(resources, bmp)
    }

    private fun pinBitmap(): BitmapDrawable {
        val s = dp(48)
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

    private fun setupOverlays() {
        mapView.overlays.add(MapEventsOverlay(object : MapEventsReceiver {
            override fun singleTapConfirmedHelper(p: GeoPoint): Boolean {
                pendingPoint = p
                destMarker?.let { mapView.overlays.remove(it) }
                destMarker = Marker(mapView).apply {
                    position = p; icon = pinBitmap(); setAnchor(Marker.ANCHOR_CENTER, Marker.ANCHOR_BOTTOM)
                }
                mapView.overlays.add(destMarker); mapView.invalidate()

                tvPlaceTitle.text = "Выбранная точка"
                tvPlaceSub.text = "Ш: %.4f, Д: %.4f".format(p.latitude, p.longitude)
                placeCard.visibility = View.VISIBLE

                Thread {
                    try {
                        val ad = JSONObject(httpGet("https://nominatim.openstreetmap.org/reverse?format=json&zoom=18&accept-language=ru&lat=${p.latitude}&lon=${p.longitude}"))
                        val name = ad.optString("display_name", "Точка на карте")
                        runOnUiThread {
                            if (pendingPoint == p) {
                                tvPlaceTitle.text = name.substringBefore(",")
                                tvPlaceSub.text = name
                            }
                        }
                    } catch (e: Exception) {}
                }.start()
                return true
            }
            override fun longPressHelper(p: GeoPoint): Boolean { setStart(p); return true }
        }))
        mapView.overlays.add(CopyrightOverlay(this))
        accCircle = Polygon(mapView).apply {
            fillPaint.color = 0x264285F4; outlinePaint.color = Color.TRANSPARENT; outlinePaint.strokeWidth = 0f; isEnabled = false
        }
        trackLine = Polyline(mapView).apply {
            outlinePaint.color = 0x889AA0A6.toInt(); outlinePaint.strokeWidth = dp(4).toFloat(); outlinePaint.strokeCap = Paint.Cap.ROUND
        }
        routeLine = Polyline(mapView).apply {
            outlinePaint.color = 0xFF1A73E8.toInt(); outlinePaint.strokeWidth = dp(8).toFloat(); outlinePaint.strokeCap = Paint.Cap.ROUND
        }
        arrow = Marker(mapView).apply {
            icon = arrowBitmap(); setAnchor(Marker.ANCHOR_CENTER, Marker.ANCHOR_CENTER); setInfoWindow(null); isEnabled = false
        }
        mapView.overlays.add(accCircle); mapView.overlays.add(trackLine); mapView.overlays.add(routeLine); mapView.overlays.add(arrow)
    }

    private fun setStart(p: GeoPoint) {
        lat = p.latitude; lon = p.longitude; hasPos = true
        errM = 30.0; distM = 0.0
        trackPts.clear(); trackPts.add(GeoPoint(lat, lon))
        lastTrackLat = lat; lastTrackLon = lon
        trackLine.setPoints(trackPts)
        shownHeading = norm360(sensorHeading + headingOffset)
        lastDrawLat = 0.0; lastDrawLon = 0.0
        updateMap()
    }

    private val tick = object : Runnable {
        override fun run() {
            val now = System.currentTimeMillis()
            val dt = (now - lastTick) / 1000.0
            lastTick = now
            val obdFresh = obdState == 2 && now - lastObdMs < 3000
            val gpsFresh = now - gpsMs < 5000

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

            if (hasPos && v > 0.3) {
                val d = v * dt
                val h = Math.toRadians(headingDeg)
                lat += Math.toDegrees(d * cos(h) / 6371000.0)
                lon += Math.toDegrees(d * sin(h) / (6371000.0 * cos(Math.toRadians(lat))))
                distM += d
                errM = minOf(errM + d * 0.03, 3000.0)
                val tx = (lat - lastTrackLat) * 110540.0
                val ty = (lon - lastTrackLon) * 111320.0 * cos(Math.toRadians(lat))
                if (tx * tx + ty * ty > 25.0) {
                    trackPts.add(GeoPoint(lat, lon))
                    lastTrackLat = lat; lastTrackLon = lon
                    if (trackPts.size > 3000) trackPts.removeAt(0)
                    trackLine.setPoints(trackPts)
                }
            }
            updateMap()
            navUpdate()
            updateStreet()
            pushCarState(v * 3.6)

            tvSpeed.text = "%.0f".format(v * 3.6)
            if (obdFresh) {
                tvRpm.text = "RPM: %.0f".format(obdRpm)
                tvTemp.text = "Temp: ${obdTemp}°C"
                tvTemp.setTextColor(if (obdTemp > tempAlertLimit) Color.RED else Color.DKGRAY)
            } else {
                tvRpm.text = "RPM: --"
                tvTemp.text = "Temp: --°C"
                tvTemp.setTextColor(Color.DKGRAY)
            }

            tvInfo.text = if (!hasPos) "Жду GPS…" else "Курс %.0f° · %.1f км\n%s".format(headingDeg, distM / 1000,
                if (gpsFresh) "GPS ±%.0f м".format(gpsAcc) else "Рух без GPS · по приборам ~±%.0f м".format(errM))
            tvGps.text = if (gpsFresh) "● GPS" else "● GPS нет"
            tvGps.setTextColor(if (gpsFresh) 0xFF1E8E3E.toInt() else 0xFF5F6368.toInt())
            tvObd.text = when { obdFresh -> "● OBD"; obdState == 1 -> "● OBD…"; obdState == 3 -> "● OBD ошибка"; else -> "● OBD нет" }
            tvObd.setTextColor(when { obdFresh -> 0xFF1E8E3E.toInt(); obdState == 1 -> 0xFFF9AB00.toInt()
                obdState == 3 -> 0xFFD93025.toInt(); else -> 0xFF5F6368.toInt() })

            ui.postDelayed(this, 200)
        }
    }

    private val frameCb = object : Choreographer.FrameCallback {
        override fun doFrame(t: Long) {
            if (t - lastFrameNs >= 30_000_000L) {
                lastFrameNs = t
                val target = norm360(sensorHeading + headingOffset)
                val diff = norm180(target - shownHeading)
                if (abs(diff) > 0.15) {
                    shownHeading = norm360(shownHeading + diff * 0.35)
                    applyRotation()
                }
            }
            Choreographer.getInstance().postFrameCallback(this)
        }
    }

    private fun applyRotation() {
        if (!hasPos) return
        if (follow && rotateOn) { mapView.mapOrientation = (-shownHeading).toFloat(); arrow.rotation = 0f }
        else { if (follow) mapView.mapOrientation = 0f; arrow.rotation = (-shownHeading).toFloat(); mapView.invalidate() }
    }

    private fun updateMap() {
        if (!hasPos) return
        val p = GeoPoint(lat, lon)
        arrow.position = p; arrow.isEnabled = true
        val moved = abs(lat - lastDrawLat) > 1e-6 || abs(lon - lastDrawLon) > 1e-6
        if (moved || abs(errM - lastCircleErr) > 3) {
            accCircle.points = Polygon.pointsAsCircle(p, maxOf(errM, 5.0)); accCircle.isEnabled = true
            lastCircleErr = errM
        }
        if (follow) {
            if (firstFollow) { mapView.controller.setZoom(17.0); firstFollow = false; applyRotation() }
            if (moved) mapView.controller.setCenter(p)
        }
        if (moved) { lastDrawLat = lat; lastDrawLon = lon; mapView.invalidate() }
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
                    .mapNotNull { try { lm.getLastKnownLocation(it) } catch (e: Exception) { null } }.minByOrNull { it.accuracy }
                if (last != null) { setStart(GeoPoint(last.latitude, last.longitude)); errM = last.accuracy.toDouble().coerceAtLeast(30.0) }
            }
            lm.requestLocationUpdates(LocationManager.GPS_PROVIDER, 1000L, 0f, locListener, Looper.getMainLooper())
            locStarted = true
        } catch (e: Exception) {}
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
        if (l.accuracy > 40f) return
        val now = System.currentTimeMillis()
        lastGpsFixMs = now
        gpsMs = now; gpsAcc = l.accuracy.toDouble(); gpsSpeed = if (l.hasSpeed()) l.speed.toDouble() else 0.0
        val a = gpsAcc.coerceAtLeast(3.0)
        if (!hasPos) { setStart(GeoPoint(l.latitude, l.longitude)); errM = a }
        else {
            val k = errM * errM / (errM * errM + a * a)
            lat += k * (l.latitude - lat); lon += k * (l.longitude - lon)
            errM = sqrt(1.0 / (1.0 / (errM * errM) + 1.0 / (a * a)))
        }
        if (l.hasBearing() && l.speed > 3f) {
            val target = norm180(l.bearing.toDouble() - sensorHeading)
            headingOffset = norm180(headingOffset + 0.15 * norm180(target - headingOffset))
        }
    }

    override fun onSensorChanged(e: SensorEvent) {
        val r = FloatArray(9); val r2 = FloatArray(9); val o = FloatArray(3)
        SensorManager.getRotationMatrixFromVector(r, e.values)
        SensorManager.remapCoordinateSystem(r, SensorManager.AXIS_X, SensorManager.AXIS_Z, r2)
        SensorManager.getOrientation(r2, o)
        var az = Math.toDegrees(o[0].toDouble())
        if (hasPos) az += GeomagneticField(lat.toFloat(), lon.toFloat(), 0f, System.currentTimeMillis()).declination
        val a = Math.toRadians(az)
        sinSum = sinSum * 0.75 + sin(a) * 0.25; cosSum = cosSum * 0.75 + cos(a) * 0.25
        sensorHeading = Math.toDegrees(atan2(sinSum, cosSum))
    }
    override fun onAccuracyChanged(s: Sensor?, a: Int) {}

    private fun httpGet(u: String): String {
        val c = URL(u).openConnection() as HttpURLConnection
        c.setRequestProperty("User-Agent", "SteepRapMap/1.0")
        c.connectTimeout = 8000; c.readTimeout = 12000
        if (c.responseCode !in 200..299) throw Exception("HTTP ${c.responseCode}")
        return c.inputStream.bufferedReader().readText()
    }

    private class Hit(val d: Double, val title: String, val sub: String, val p: GeoPoint)
    private class Cat(val words: List<String>, val tags: String, val label: String)
    private val cats = listOf(
        Cat(listOf("атб", "atb", "атб-маркет"), "[\"name\"~\"АТБ|ATB\",i]", "АТБ Маркет"),
        Cat(listOf("сильпо", "silpo"), "[\"name\"~\"Сільпо|Сильпо\",i]", "Сільпо"),
        Cat(listOf("банкомат", "банкоматы", "атм", "atm"), "[\"amenity\"=\"atm\"]", "Банкомат"),
        Cat(listOf("аптека", "аптеки"), "[\"amenity\"=\"pharmacy\"]", "Аптека"),
        Cat(listOf("заправка", "азс", "бензин"), "[\"amenity\"=\"fuel\"]", "АЗС"),
        Cat(listOf("кафе"), "[\"amenity\"=\"cafe\"]", "Кафе"),
        Cat(listOf("ресторан"), "[\"amenity\"=\"restaurant\"]", "Ресторан"),
        Cat(listOf("парковка", "паркинг"), "[\"amenity\"=\"parking\"]", "Парковка"),
        Cat(listOf("банк"), "[\"amenity\"=\"bank\"]", "Банк"),
        Cat(listOf("автомойка", "мойка"), "[\"amenity\"=\"car_wash\"]", "Автомойка")
    )

    private fun nearby(q: String): List<Triple<String, String, GeoPoint>> {
        if (!hasPos) return emptyList()
        val ql = q.lowercase().trim()
        val cat = cats.firstOrNull { kw -> ql.split(" ").any { it in kw.words } }
        val la = lat; val lo = lon
        val body = if (cat != null) {
            "nwr${cat.tags}(around:8000,$la,$lo);"
        } else {
            val n = ql.replace(Regex("[^\\p{L}\\p{N} ]"), "")
            if (n.length < 2) return emptyList()
            "nwr[\"name\"~\"$n\",i](around:8000,$la,$lo);nwr[\"brand\"~\"$n\",i](around:8000,$la,$lo);"
        }
        val data = "[out:json][timeout:12];($body);out center 80;"
        val els = JSONObject(httpGet("https://overpass-api.de/api/interpreter?data=" + URLEncoder.encode(data, "UTF-8")))
            .getJSONArray("elements")
        val hits = ArrayList<Hit>()
        for (i in 0 until els.length()) {
            val e = els.getJSONObject(i)
            val tg = e.optJSONObject("tags") ?: continue
            val plat: Double; val plon: Double
            if (e.has("lat")) { plat = e.getDouble("lat"); plon = e.getDouble("lon") }
            else { val c = e.optJSONObject("center") ?: continue; plat = c.getDouble("lat"); plon = c.getDouble("lon") }
            val d = distM(la, lo, plat, plon)
            val nm = tg.optString("name").ifBlank { tg.optString("brand") }.ifBlank { "Объект" }
            val addr = listOf(tg.optString("addr:street"), tg.optString("addr:housenumber")).filter { it.isNotBlank() }.joinToString(" ")
            val timeMins = (d / 500.0 * 60.0).toInt().coerceAtLeast(1)
            val sub = "${fmtDist(d)} · ~$timeMins мин" + if (addr.isNotBlank()) " · $addr" else ""
            hits.add(Hit(d, nm, sub, GeoPoint(plat, plon)))
        }
        return hits.sortedBy { it.d }.distinctBy { it.title + it.sub }.take(8).map { Triple(it.title, it.sub, it.p) }
    }

    private fun hideSuggestions() { sugReq++; sugCard.visibility = View.GONE; sugBox.removeAllViews() }

    private fun onQueryChanged(q: String) {
        sugRunnable?.let { ui.removeCallbacks(it) }
        if (suppressSug) return
        val t = q.trim()
        if (t.length < 2) { hideSuggestions(); return }
        val r = Runnable { fetchSuggestions(t) }
        sugRunnable = r; ui.postDelayed(r, 400)
    }

    private fun fetchSuggestions(q: String) {
        val id = ++sugReq
        val bias = if (hasPos) "&lat=$lat&lon=$lon" else ""
        Thread {
            try {
                val near = try { nearby(q) } catch (e: Exception) { emptyList() }
                if (near.isNotEmpty()) {
                    runOnUiThread { if (id == sugReq) showSuggestions(near) }
                    return@Thread
                }
                val fs = JSONObject(httpGet("https://photon.komoot.io/api/?limit=6$bias&q=" + URLEncoder.encode(q, "UTF-8")))
                    .getJSONArray("features")
                val items = ArrayList<Triple<String, String, GeoPoint>>()
                for (i in 0 until fs.length()) {
                    val f = fs.getJSONObject(i)
                    val pr = f.getJSONObject("properties")
                    val c = f.getJSONObject("geometry").getJSONArray("coordinates")
                    val name = pr.optString("name")
                    val line = listOf(pr.optString("street"), pr.optString("housenumber")).filter { it.isNotBlank() }.joinToString(" ")
                    val city = pr.optString("city").ifBlank { pr.optString("state") }
                    val title = if (name.isNotBlank()) name else line
                    val sub = listOf(line, city).filter { it.isNotBlank() }.joinToString(", ")
                    if (title.isNotBlank()) items.add(Triple(title, sub, GeoPoint(c.getDouble(1), c.getDouble(0))))
                }
                runOnUiThread { if (id == sugReq) showSuggestions(items) }
            } catch (ex: Exception) {}
        }.start()
    }

    private fun showSuggestions(items: List<Triple<String, String, GeoPoint>>) {
        sugBox.removeAllViews()
        if (items.isEmpty()) { sugCard.visibility = View.GONE; return }
        for ((title, sub, p) in items) {
            val row = LinearLayout(this).apply {
                orientation = LinearLayout.VERTICAL; setPadding(dp(18), dp(10), dp(18), dp(10))
                addView(TextView(this@MainActivity).apply {
                    text = title; textSize = 15f; setTypeface(typeface, Typeface.BOLD); maxLines = 1
                })
                if (sub.isNotBlank()) addView(TextView(this@MainActivity).apply {
                    text = sub; textSize = 12f; alpha = .7f; maxLines = 1
                })
                setOnClickListener { pickSuggestion(title, sub, p) }
            }
            sugBox.addView(row)
        }
        sugCard.visibility = View.VISIBLE; sugCard.animate().alpha(1f).setDuration(200).start()
    }

    private fun pickSuggestion(title: String, sub: String, p: GeoPoint) {
        suppressSug = true
        searchEt.setText(title); searchEt.setSelection(searchEt.text.length)
        suppressSug = false; hideSuggestions()
        (getSystemService(INPUT_METHOD_SERVICE) as InputMethodManager).hideSoftInputFromWindow(searchEt.windowToken, 0)
        destMarker?.let { mapView.overlays.remove(it) }
        destMarker = Marker(mapView).apply { position = p; icon = pinBitmap(); setAnchor(Marker.ANCHOR_CENTER, Marker.ANCHOR_BOTTOM) }
        mapView.overlays.add(destMarker)
        tvPlaceTitle.text = title; tvPlaceSub.text = sub.ifBlank { "Выбранный объект" }
        placeCard.visibility = View.VISIBLE; pendingPoint = p
        mapView.controller.animateTo(p)
    }

    private fun search(q: String) {
        if (q.isBlank()) return
        hideSuggestions()
        (getSystemService(INPUT_METHOD_SERVICE) as InputMethodManager).hideSoftInputFromWindow(searchEt.windowToken, 0)
        Thread {
            try {
                val near = nearby(q)
                if (near.isNotEmpty()) {
                    val first = near[0]
                    runOnUiThread { pickSuggestion(first.first, first.second, first.third) }
                    return@Thread
                }
                val r = JSONArray(httpGet("https://nominatim.openstreetmap.org/search?format=json&limit=1&accept-language=ru&q=" + URLEncoder.encode(q, "UTF-8")))
                if (r.length() == 0) { runOnUiThread { Toast.makeText(this, "Ничего не найдено", Toast.LENGTH_SHORT).show() }; return@Thread }
                val o = r.getJSONObject(0)
                val p = GeoPoint(o.getString("lat").toDouble(), o.getString("lon").toDouble())
                val name = o.optString("display_name")
                runOnUiThread { pickSuggestion(name.substringBefore(","), name, p) }
            } catch (ex: Exception) {}
        }.start()
    }

    private fun updateStreet() {
        val now = System.currentTimeMillis()
        if (!hasPos || geoBusy || now - lastGeoMs < 4000 || distM(lat, lon, lastGeoLat, lastGeoLon) < 80) return
        geoBusy = true; lastGeoMs = now; lastGeoLat = lat; lastGeoLon = lon
        val la = lat; val lo = lon
        Thread {
            try {
                val ad = JSONObject(httpGet("https://nominatim.openstreetmap.org/reverse?format=json&zoom=18&accept-language=ru&lat=$la&lon=$lo"))
                    .optJSONObject("address")
                val name = listOf(ad?.optString("road") ?: "", ad?.optString("house_number") ?: "").filter { it.isNotBlank() }.joinToString(", ")
                runOnUiThread { if (name.isNotBlank()) { street = name; tvStreet.text = name } }
            } catch (e: Exception) {} finally { geoBusy = false }
        }.start()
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
        destGeo = dest; requestRoute(true)
    }

    private fun requestRoute(first: Boolean) {
        val dest = destGeo ?: return
        lastRerouteMs = System.currentTimeMillis()
        val url = "https://router.project-osrm.org/route/v1/driving/$lon,$lat;${dest.longitude},${dest.latitude}?overview=false&steps=true&geometries=polyline"
        Thread {
            try {
                val j = JSONObject(httpGet(url))
                if (j.getString("code") != "Ok") throw Exception("Ошибка")
                val route = j.getJSONArray("routes").getJSONObject(0)
                val js = route.getJSONArray("legs").getJSONObject(0).getJSONArray("steps")
                val newSteps = ArrayList<Step>(); val pts = ArrayList<GeoPoint>()
                for (i in 0 until js.length()) {
                    val s = js.getJSONObject(i)
                    val man = s.getJSONObject("maneuver")
                    val g = decode(s.getString("geometry"))
                    pts.addAll(g)
                    val ml = man.getJSONArray("location")
                    val end = g.lastOrNull() ?: GeoPoint(ml.getDouble(1), ml.getDouble(0))
                    newSteps.add(Step(ruInstr(man.getString("type"), man.optString("modifier", ""), s.optString("name", ""), man.optInt("exit", 0)), end.latitude, end.longitude))
                }
                val total = route.getDouble("distance")
                runOnUiThread { applyRoute(newSteps, pts, first, total) }
            } catch (ex: Exception) {}
        }.start()
    }

    private fun applyRoute(newSteps: ArrayList<Step>, pts: ArrayList<GeoPoint>, first: Boolean, total: Double) {
        if (newSteps.isEmpty()) return
        steps.clear(); steps.addAll(newSteps); stepIdx = 0
        routePts = pts; offCount = 0; routeLine.setPoints(pts); navCard.visibility = View.VISIBLE
        val start = steps[0].text
        if (first) { follow = true; firstFollow = true; say("Маршрут построен, ${fmtDist(total)}. $start") }
        else say("Маршрут перестроен. $start")
    }

    private fun stopRoute(cancelSpeech: Boolean = true) {
        steps.clear(); routePts = ArrayList(); routeLine.setPoints(ArrayList<GeoPoint>())
        navCard.visibility = View.GONE; destGeo = null
        destMarker?.let { mapView.overlays.remove(it) }; destMarker = null
        if (cancelSpeech) tts?.stop()
        mapView.invalidate()
    }

    private fun distToRoute(): Double {
        if (routePts.size < 2) return 0.0
        val kx = cos(Math.toRadians(lat)) * 111320.0; val ky = 110540.0
        var best = Double.MAX_VALUE
        for (i in 0 until routePts.size - 1) {
            val ax = (routePts[i].longitude - lon) * kx; val ay = (routePts[i].latitude - lat) * ky
            val bx = (routePts[i + 1].longitude - lon) * kx; val by = (routePts[i + 1].latitude - lat) * ky
            val dx = bx - ax; val dy = by - ay; val l2 = dx * dx + dy * dy
            val t = if (l2 == 0.0) 0.0 else (-(ax * dx + ay * dy) / l2).coerceIn(0.0, 1.0)
            best = minOf(best, sqrt((ax + t * dx).let { it * it } + (ay + t * dy).let { it * it }))
        }
        return best
    }

    private fun navUpdate() {
        if (steps.isEmpty() || !hasPos) return
        navTick++
        val cur = steps[stepIdx]
        val d = distM(lat, lon, cur.endLat, cur.endLon)
        val last = stepIdx == steps.size - 1
        val what = if (last) "Вы прибыли" else steps[stepIdx + 1].text.ifBlank { "Прямо" }

        if (!last) {
            if (d < 500 && !cur.s500) { cur.s500 = true; if (d > 300) say("Через 500 метров. $what") }
            if (d < 200 && !cur.s200) { cur.s200 = true; if (d > 100) say("Через ${((d / 50).toInt() * 50).coerceAtLeast(50)} метров. $what") }
            if (d < 60 && !cur.sNow) { cur.sNow = true; say(what) }
        }
        if (d < 30) { if (last) { say("Вы прибыли"); stopRoute(false); return }; stepIdx++ }
        tvNav.text = "${fmtDist(d)}  ·  $what"
        if (navTick % 5 == 0) {
            val off = distToRoute()
            offCount = if (off > maxOf(60.0, errM * 2)) offCount + 1 else 0
            if (offCount >= 3 && System.currentTimeMillis() - lastRerouteMs > 10000) {
                offCount = 0; say("Маршрут перестраивается"); requestRoute(false)
            }
        }
    }

    private fun downloadArea() {
        val bb = mapView.boundingBox
        val cm = CacheManager(mapView)
        val n = cm.possibleTilesInArea(bb, 13, 16)
        if (n > 1500) { Toast.makeText(this, "Район слишком большой.", Toast.LENGTH_SHORT).show(); return }
        cm.downloadAreaAsync(this, bb, 13, 16)
    }

    private fun pickDevice() {
        if (Build.VERSION.SDK_INT >= 31 && ContextCompat.checkSelfPermission(this, Manifest.permission.BLUETOOTH_CONNECT) != PackageManager.PERMISSION_GRANTED) {
            ActivityCompat.requestPermissions(this, arrayOf(Manifest.permission.BLUETOOTH_CONNECT), 2); return
        }
        @SuppressLint("MissingPermission")
        val devices = (getSystemService(BLUETOOTH_SERVICE) as BluetoothManager).adapter?.bondedDevices?.toList().orEmpty()
        if (devices.isEmpty()) { Toast.makeText(this, "Спарть ELM327 в настройках Bluetooth", Toast.LENGTH_SHORT).show(); return }
        @SuppressLint("MissingPermission")
        val names = devices.map { "${it.name}\n${it.address}" }.toTypedArray()
        AlertDialog.Builder(this).setTitle("Выбери ELM327").setItems(names) { _, i -> connect(devices[i]) }.show()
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
                sock.connect(); sock.soTimeout = 3000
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
                    val iSpeed = rSpeed.indexOf("410D")
                    if (iSpeed >= 0 && rSpeed.length >= iSpeed + 6) {
                        obdKmh = rSpeed.substring(iSpeed + 4, iSpeed + 6).toInt(16).toDouble()
                        lastObdMs = System.currentTimeMillis()
                    }

                    val rRpm = cmd("010C").replace(" ", "").replace("\r", "").replace("\n", "")
                    val iRpm = rRpm.indexOf("410C")
                    if (iRpm >= 0 && rRpm.length >= iRpm + 8) {
                        val hex = rRpm.substring(iRpm + 4, iRpm + 8).take(4)
                        if (hex.length == 4) {
                            obdRpm = hex.toInt(16) / 4.0
                        }
                    }

                    val rTemp = cmd("0105").replace(" ", "").replace("\r", "").replace("\n", "")
                    val iTemp = rTemp.indexOf("4105")
                    if (iTemp >= 0 && rTemp.length >= iTemp + 6) {
                        val t = rTemp.substring(iTemp + 4, iTemp + 6).toInt(16) - 40
                        obdTemp = t
                        if (t > tempAlertLimit) {
                            say("Внимание, температура двигателя повышенная, $t градусов")
                        }
                    }

                    Thread.sleep(200)
                }
                sock.close()
            } catch (ex: Exception) { obdState = 3 }
        }.also { it.start() }
    }

    override fun onResume() {
        super.onResume(); mapView.onResume(); checkLocation()
        Choreographer.getInstance().postFrameCallback(frameCb)
        sm.getDefaultSensor(Sensor.TYPE_ROTATION_VECTOR)?.let { sm.registerListener(this, it, SensorManager.SENSOR_DELAY_GAME) }
    }
    override fun onPause() { super.onPause(); mapView.onPause(); Choreographer.getInstance().removeFrameCallback(frameCb) }
    override fun onStop() { super.onStop(); permAsked = false }
    override fun onDestroy() {
        super.onDestroy(); sm.unregisterListener(this)
        try { lm.removeUpdates(locListener) } catch (e: Exception) {}
        obdThread?.interrupt(); ui.removeCallbacksAndMessages(null); tts?.shutdown(); mapView.onDetach()
    }
}