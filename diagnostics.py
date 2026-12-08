"""Диагностика производительности для board.py. Обычный запуск этот модуль не импортирует.

    python board.py --perf              раз в секунду печатает разбивку времени отрисовки (и пишет в board_perf.log)
    python board.py --perf --gl         то же с OpenGL-вьюпортом
    python board.py --gl --samples=N    число MSAA-сэмплов у OpenGL-вьюпорта (0 = выкл, по умолчанию 4)
    BOARD_PERF=1                        то же, что --perf

Горячие клавиши (только с --perf), каждая пишет строку в лог:
    F5   CacheBackground вкл/выкл
    F7   кеш карточек и скрепок (DeviceCoordinateCache) вкл/выкл
    F9   убрать/вернуть наклон карточек (только для замера)
    F10  ItemCoordinateCache под текущий зум вкл/выкл (только для замера)

Интеграция в board.py: install(globals()) после определения классов и до создания окна, attach(view) в BoardView.__init__,
gl_samples(4) при создании OpenGL-вьюпорта. Замеры снаружи оборачивают методы классов, поэтому сама логика приложения о них не знает.
"""
import math
import os
import sys
from pathlib import Path

from PySide6.QtCore import QElapsedTimer, QSize
from PySide6.QtGui import QKeySequence, QShortcut
from PySide6.QtWidgets import QGraphicsItem, QGraphicsView

LOG_PATH = Path(__file__).with_name("board_perf.log")

PERF_ITEMS = {}      # {класс: [вызовов paint, мс]} за текущую отрисовку
PERF_BG = [0.0]      # [мс в drawBackground за текущую отрисовку]


def wanted():
    """Включены ли замеры (--perf или BOARD_PERF)."""
    return bool(os.environ.get("BOARD_PERF")) or "--perf" in sys.argv


def gl_samples(default):
    """Число MSAA-сэмплов: --samples=N (0 = выкл), иначе default."""
    ns = default
    for arg in sys.argv:
        if arg.startswith("--samples="):
            ns = max(0, int(arg.split("=", 1)[1]))
    return ns


def install(ns):
    """Оборачивает методы классов board.py замерами. ns — globals() board.py. Звать до создания BoardView."""
    if not wanted():
        return
    Board, BoardView = ns["Board"], ns["BoardView"]

    # --- paint() элементов: сколько вызовов и мс на кадр по классам ---
    def timed_item(orig, name):
        def paint(self, p, option, widget=None):
            t = QElapsedTimer()
            t.start()
            orig(self, p, option, widget)
            a = PERF_ITEMS.setdefault(name, [0, 0.0])
            a[0] += 1
            a[1] += t.nsecsElapsed() / 1e6
        return paint
    for name in ("Shadow", "PhotoCard", "NoteCard", "NewsCard", "Thread", "ClipItem", "ClipHints"):
        cls = ns[name]
        cls.paint = timed_item(cls.paint, cls.__name__)

    # --- время в drawBackground ---
    orig_bg = Board.drawBackground

    def drawBackground(self, p, rect):
        tm = QElapsedTimer()
        tm.start()
        orig_bg(self, p, rect)
        PERF_BG[0] += tm.nsecsElapsed() / 1e6
    Board.drawBackground = drawBackground

    # --- время целых методов: сдвиг и тик зума ---
    def timed(name, stage):
        orig = getattr(BoardView, name)

        def w(self, *a):
            d = getattr(self, "_diag", None)
            if d is None:
                return orig(self, *a)
            tm = QElapsedTimer()
            tm.start()
            r = orig(self, *a)
            d.add(stage, tm.nsecsElapsed() / 1e6)
            return r
        setattr(BoardView, name, w)
    timed("_pan_flush", "flush")
    timed("scrollContentsBy", "scroll")
    timed("_zoom_tick", "ztick")

    # --- стадии отрисовки: метка времени после каждой стадии (t1 сцена, t2 оверлей, t3 указатель, t4 шкаф и меню) ---
    def stage(name, key):
        orig = getattr(BoardView, name)

        def w(self, *a):
            r = orig(self, *a)
            d = getattr(self, "_diag", None)
            if d is not None:
                d.mark(key)
            return r
        setattr(BoardView, name, w)
    stage("_paint_scene", "t1")
    stage("_paint_overlay", "t2")
    stage("_paint_guide", "t3")
    stage("_paint_ui", "t4")

    orig_paint = BoardView.paintEvent

    def paintEvent(self, e):
        d = getattr(self, "_diag", None)
        if d is None:
            return orig_paint(self, e)
        d.begin_paint()
        orig_paint(self, e)
        d.end_paint(e)
    BoardView.paintEvent = paintEvent


def attach(view):
    """Подключает замеры и горячие клавиши к окну."""
    if not wanted():
        return
    view._diag = Diagnostics(view)


class Diagnostics:
    def __init__(self, view):
        self.view = view
        self.acc = {}
        self.clk = QElapsedTimer()
        self.clk.start()
        self.flags = {"bgc": 0, "cc": 1, "rot0": 0, "ic": 0}
        self.timer = QElapsedTimer()                       # время с начала paintEvent
        self.t = {}
        self.gl_printed = False
        QShortcut(QKeySequence("F5"), view).activated.connect(self.toggle_bgc)
        QShortcut(QKeySequence("F7"), view).activated.connect(self.toggle_cc)
        QShortcut(QKeySequence("F9"), view).activated.connect(self.toggle_rot)
        QShortcut(QKeySequence("F10"), view).activated.connect(self.toggle_ic)
        self.log("[perf] вьюпорт: " + ("OpenGL (--gl)" if view._gl else "программный"))
        self.log("[perf] замеры включены, лог: " + str(LOG_PATH))

    # --- отрисовка ---
    def begin_paint(self):
        self.timer.start()
        self.t = {}
        PERF_BG[0] = 0.0
        PERF_ITEMS.clear()

    def mark(self, key):
        self.t[key] = self.timer.nsecsElapsed() / 1e6
        if key == "t1":                                    # поштучные замеры paint() за этот кадр — в накопитель
            for k, (c, ms) in PERF_ITEMS.items():
                self.add("it:" + k, ms)
                self.add("ic:" + k, c)
            PERF_ITEMS.clear()

    def end_paint(self, e):
        v = self.view
        t = self.t
        if v._gl:
            if not self.gl_printed:
                self.gl_printed = True
                try:
                    vp = v.viewport()
                    cx = vp.context()
                    print(f"[gl] valid={vp.isValid()} ctx={cx.isValid() if cx else None} "
                          f"ver={cx.format().majorVersion()}.{cx.format().minorVersion() if cx else ''} "
                          f"samples={vp.format().samples()}", flush=True)
                except Exception as ex:
                    print(f"[gl] диагностика не удалась: {ex}", flush=True)
            self.add("scene", t["t1"])
            self.add("bg", PERF_BG[0])
            self.add("paint", t["t1"], 1.0)
            self.report()
            return
        r = v.viewport().rect()
        rb = e.region().boundingRect()
        self.add("scene", t["t1"])
        self.add("bg", PERF_BG[0])
        self.add("ov", t["t2"] - t["t1"])
        self.add("guide", t["t3"] - t["t2"])
        self.add("ui", t["t4"] - t["t3"])
        self.add("paint", t["t4"], rb.width() * rb.height() / max(1, r.width() * r.height()))
        self.report()

    # --- накопление и отчёт ---
    def mode(self):
        v = self.view
        return "zoom" if v._zoom_timer.isActive() else ("pan" if v._pan_last is not None else "idle")

    def add(self, stage, ms, area=0.0):
        a = self.acc.setdefault(self.mode(), {})
        a[stage] = a.get(stage, 0.0) + ms
        a[stage + "#"] = a.get(stage + "#", 0) + 1
        if stage == "paint":
            a["area"] = a.get("area", 0.0) + area

    def log(self, line):
        print(line, flush=True)
        try:
            with open(LOG_PATH, "a", encoding="utf-8") as fh:
                fh.write(line + "\n")
        except OSError:
            pass

    def report(self):
        if self.clk.elapsed() < 1000:
            return
        v = self.view
        vp = v.viewport()
        for mode, a in self.acc.items():
            n = a.get("paint#", 0)
            if not n:
                continue
            f = lambda k, c=n: a.get(k, 0.0) / max(1, a.get(k + "#", c))
            self.log(f"[perf] {mode:4s} {vp.width()}x{vp.height()} dpr{vp.devicePixelRatioF():.2f} zoom x{v.transform().m11():.2f}: {n} paint/s | "
                     f"paintEvent {f('paint'):.1f} ms = scene {f('scene'):.1f} (bg {f('bg'):.1f}) + overlay {f('ov'):.1f}"
                     f" + guide {f('guide'):.1f} + drawer/menu {f('ui'):.1f} | "
                     f"repaint area {a['area'] / n * 100:.0f}% | "
                     f"scrollContentsBy {f('scroll'):.1f} ms x{a.get('scroll#', 0)} | "
                     f"zoom_tick {f('ztick'):.1f} ms x{a.get('ztick#', 0)} | pan_flush {f('flush'):.1f} ms x{a.get('flush#', 0)}")
            its = sorted(k[3:] for k in a if k.startswith("it:") and not k.endswith("#"))
            if its:
                self.log("       per frame: " + "; ".join(f"{k} {a['ic:' + k] / n:.1f} calls {a['it:' + k] / n:.1f} ms" for k in its)
                         + f" | bgc={self.flags['bgc']} cardcache={self.flags['cc']} rot0={self.flags['rot0']} itemcache={self.flags['ic']}")
        self.acc = {}
        self.clk.restart()

    # --- тестовые переключатели ---
    def toggle_bgc(self):
        v = self.view
        on = self.flags["bgc"] = 1 - self.flags["bgc"]
        v.setCacheMode(QGraphicsView.CacheModeFlag.CacheBackground if on else QGraphicsView.CacheModeFlag.CacheNone)
        self.log(f"[perf] F5: CacheBackground = {on}")

    def toggle_rot(self):
        # ТОЛЬКО ДЛЯ ЗАМЕРА: убираем наклон карточек (и их теней), чтобы понять, мешает ли он кешу
        on = self.flags["rot0"] = 1 - self.flags["rot0"]
        for c in self.view.scene().cards:
            r = 0.0 if on else c.rest
            c.setRotation(r)
            c.shadow.setRotation(r)
        self.log(f"[perf] F9: наклон карточек убран = {on}")

    def toggle_ic(self):
        # ТОЛЬКО ДЛЯ ЗАМЕРА: ItemCoordinateCache размером под текущий зум (картинка карточки живёт, пока не сменится зум)
        v = self.view
        on = self.flags["ic"] = 1 - self.flags["ic"]
        z = v.transform().m11()
        for c in v.scene().cards:
            if on:
                br = c.boundingRect()
                c.setCacheMode(QGraphicsItem.CacheMode.ItemCoordinateCache,
                               QSize(max(1, math.ceil(br.width() * z)), max(1, math.ceil(br.height() * z))))
            else:
                c.setCacheMode(QGraphicsItem.CacheMode.DeviceCoordinateCache if self.flags["cc"]
                               else QGraphicsItem.CacheMode.NoCache)
        self.log(f"[perf] F10: ItemCoordinateCache = {on} (зум x{z:.2f})")

    def toggle_cc(self):
        v = self.view
        on = self.flags["cc"] = 1 - self.flags["cc"]
        mode = QGraphicsItem.CacheMode.DeviceCoordinateCache if on else QGraphicsItem.CacheMode.NoCache
        for c in v.scene().cards:
            c.setCacheMode(mode)
        for cl in v.scene().clips:                         # скрепки кешируются так же, как карточки
            for it in (cl.over, cl.under):
                it.setCacheMode(mode)
        self.log(f"[perf] F7: кеш карточек и скрепок = {on}")
