package com.example.deadmap

import org.osmdroid.util.GeoPoint
import java.util.concurrent.CopyOnWriteArrayList

/** Общее состояние навигатора: телефон пишет, экран машины (Android Auto) читает. */
object NavState {
    @Volatile var hasPos = false
    @Volatile var lat = 0.0
    @Volatile var lon = 0.0
    @Volatile var heading = 0.0
    @Volatile var speedKmh = 0.0
    @Volatile var street = ""
    @Volatile var navigating = false
    @Volatile var maneuver = ""
    @Volatile var maneuverDist = 0.0
    @Volatile var track: List<GeoPoint> = emptyList()
    @Volatile var route: List<GeoPoint> = emptyList()
    @Volatile var cancelRequest: (() -> Unit)? = null
    val listeners = CopyOnWriteArrayList<() -> Unit>()
    fun notifyChanged() { for (l in listeners) l() }
}
