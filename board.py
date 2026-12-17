"""Доска расследований — этап 1: доска, карточки, физика перетаскивания, тени.

Запуск:  pip install PySide6  &&  python board.py

Управление:
  ЛКМ по карточке      — взять и таскать
  Двойной клик по доске — новая записка; по записке — править текст; по фотке — подпись маркером
  Тащи файл-картинку в окно: под курсором повиснет полароид, отпустишь — он упадёт. Или Ctrl+V
  Ctrl+V с текстом в буфере — под курсором падает записка с этим текстом
  Колесо — зум, правая кнопка мыши — двигать доску
  Зажатое колёсико — меню: справа цвета ниток, слева записка/газета, снизу корзина, сверху поиск
  Поиск: пишешь слова — подсвечиваются карточки с похожей подписью/текстом; кнопки-фильтры
    (записки, газеты, фотки) — подсветить карточки этого типа. Esc — снять подсветку и закрыть поиск
  Двойной клик по нитке — подпись на ней
  Зажать карточку на треть секунды, не двигая — подсветится вся цепочка связанных карточек
  Нитка: тяни за булавку одной карточки и отпусти на другой. Повторить — нитка уберётся
  Скрепка: положи одну карточку поверх другой и наведи курсор на верхнюю — у края нахлёста
    появится пунктирная скрепка. Наведи на неё — подсветится, кликни — скрепка встанет,
    и карточки поедут вместе. Клик по самой скрепке снимает её
  Delete — удалить карточку под курсором (вместе с её нитками)
  Ctrl+S сохранить, Ctrl+Shift+S сохранить как, Ctrl+O открыть, Ctrl+N новая доска
  Аппаратное ускорение (OpenGL) включено по умолчанию; --nogl — программная отрисовка (с кэшем карточек и скрепок)
  Шкаф с досками: на его передней панели карточки «Сохранить» и «Сохранить как…» (красная точка — есть несохранённые правки)
  Доски лежат в папке boards рядом со скриптом: boards/<название>/board.json + images/
"""
import difflib
import importlib
import json
import math
import os
import random
import re
import shutil
import sys
import time
import traceback
import uuid
from pathlib import Path

from PySide6.QtCore import QEvent
from PySide6.QtCore import QElapsedTimer, QFile, QPoint, QPointF, QRect, QRectF, QSize, Qt, QTimer, Signal
from PySide6.QtGui import (QColor, QCursor, QFont, QFontMetrics, QGuiApplication, QImage, QImageReader,
                           QIcon, QKeySequence, QLinearGradient, QPainter, QPainterPath, QPainterPathStroker, QPen,
                           QPixmap, QRegion,
                           QPolygonF, QRadialGradient, QShortcut, QTextLayout, QTextOption, QTransform)
from PySide6.QtWidgets import (QAbstractButton, QApplication, QDialog, QDialogButtonBox, QFrame, QGraphicsItem,
                               QGraphicsObject, QLabel, QLineEdit,
                               QGraphicsScene, QGraphicsView, QInputDialog,
                               QHBoxLayout, QMessageBox, QPlainTextEdit, QToolButton, QVBoxLayout, QWidget)

import paper_dialog
from paper_dialog import PlainPasteEdit, clipboard_text
import board_history
import help_sheet

# ---------- настройки "ощущения" (крутить тут) ----------
SPRING_K = 140.0         # жёсткость пружины наклона
SPRING_C = 9.0           # затухание (меньше = дольше болтается)
TILT_PER_SPEED = 0.012   # градусов наклона на каждый px/сек скорости
TILT_MAX = 16.0          # максимальный наклон при таскании
LIFT_SCALE = 0.04        # на сколько карточка "вырастает" при подъёме
LIFT_SPEED = 16.0        # скорость подъёма/опускания
SHADOW_NEAR = 5.0        # смещение тени, когда карточка лежит
SHADOW_FAR = 26.0        # смещение тени, когда карточка в воздухе
SHADOW_LEVELS = 8        # ступеней размытия тени (между ними идёт плавный переход)
THREAD_Z = 1_000_000     # нитки лежат поверх всех карточек
# цвета ниток: основной, при наведении и оттенок свечения булавки
THREAD_COLORS = {
    "red":    {"base": "#b3232c", "hover": "#ff4d57", "glow": (255, 170, 80), "name": "Красная"},
    "yellow": {"base": "#d9a521", "hover": "#ffd54a", "glow": (255, 225, 110), "name": "Жёлтая"},
    "blue":   {"base": "#2f5fb3", "hover": "#5b8dee", "glow": (110, 170, 255), "name": "Синяя"},
}
MENU_DIST = 84           # на сколько предметы меню разлетаются от центра (px экрана)
MENU_ARC = 40            # разброс по дуге (градусы): и справа (цвета), и слева (карточки) — зеркально
MENU_DEAD = 28           # пока курсор не отъехал от точки нажатия дальше — ничего не выбрано
MENU_SPREAD = 28         # на сколько градусов можно промахнуться мимо предмета
MENU_EDGE = 105          # центр меню не ближе этого к краю окна
MENU_OPEN = 0.26         # вылет одного предмета (с)
MENU_CLOSE = 0.26        # закрытие меню и полёт карточки в ведро (с)
MENU_SPOOL = {"red": "#c62d36", "yellow": "#ffd23f", "blue": "#3d73d1"}   # намотка на катушках и нитка меню
FLY_TIME = 0.46          # новая карточка летит из меню на доску (с)
SAG_MAX = 200.0          # максимальный провис нитки (px)
SAG_RATIO = 0.42         # провис не больше этой доли расстояния между булавками: дальше нитка просто укорачивается
ROPE_SLACK = 6.0         # минимальный запас длины нитки при создании (px)
ROPE_SLACK_EXTRA = 40.0  # добавка запаса для близких булавок (с расстоянием тает)
ROPE_SLACK_DIST = 350.0  # масштаб расстояния, на котором эта добавка тает
MAX_GHOSTS = 8           # сколько полароидов-"призраков" показываем при перетаскивании файлов
MAX_PASTE = 12           # сколько картинок вставляем за один Ctrl+V (чтобы не повесить окно)
SNAP_RADIUS = 30.0       # px на экране: в этом радиусе нитка магнитится к булавке
HOLD_MS = 350            # сколько держать карточку, чтобы включился режим фокуса
DROP_TIME = 0.24         # сколько новая карточка летит вниз
DROP_HEIGHT = 90         # с какой высоты она падает (px сцены)
GROW_TIME = 0.30         # сколько нитка протягивается при появлении
WOB_TIME = 1.1           # сколько нитка дрожит после натяжения или броска карточки
WOB_DECAY = 4.5          # как быстро дрожь затухает
WOB_FREQ = 2.8           # частота дрожи, Гц
# тут лежат все сохранённые доски: рядом со скриптом, а в собранном .exe — рядом с самим exe
# (иначе в режиме onefile они упали бы во временную папку, которая стирается при выходе)
_APP_DIR = Path(sys.executable).resolve().parent if getattr(sys, "frozen", False) else Path(__file__).resolve().parent
BOARDS_DIR = _APP_DIR / "boards"
PHOTO_ASPECT_MIN = 0.7   # самый «высокий» полароид (ширина/высота фото); всё, что уже — обрезается по краям
PHOTO_ASPECT_MAX = 1.6   # самый «широкий»: панорамы и ультрашироки обрезаются до этого
PHOTO_CAPTION_H = 38     # минимальная высота нижнего поля под подпись (px)
CAPTION_MAX = 90         # максимум символов в подписи
# Режим кэша карточек и скрепок. На программном вьюпорте (--nogl) кэш ускоряет перерисовку, а на OpenGL-вьюпорте
# (он включён по умолчанию) перекладывание кэш-пиксмапов только тормозит, поэтому BoardView при OpenGL переключает его в NoCache
ITEM_CACHE_MODE = QGraphicsItem.CacheMode.DeviceCoordinateCache
NOTE_MAX = 1200          # максимум символов в записке
NEWS_HEAD_MAX = 120      # в заголовке газетной вырезки
NEWS_BODY_MAX = 1600     # и в её тексте
SNAP_OMEGA = 34.0        # жёсткость «магнита» (рад/с): чем больше, тем быстрее картинка влетает в слот
SNAP_ZETA = 0.62         # затухание при влёте: меньше 1 — лёгкий перелёт и «щелчок» в слоте
SNAP_ZETA_BACK = 0.9     # при возврате в полароид — почти без перелёта
SNAP_FRAME_IN = 0.12     # за сколько секунд рамка полароида сужается до картинки
SNAP_FRAME_OUT = 0.10    # и за сколько снова разрастается, когда снимок уводят от слота
SNAP_ENTER = 8.0         # на сколько px вокруг фото-места надо подвести снимок, чтобы он примагнитился
SNAP_HOLD = 30.0         # а чтобы отлипнуть — увести дальше (запас, чтобы не мигало на границе)
SNAP_BREATH = 1.1        # Гц: как часто «дышит» прозрачность, пока снимок над фото-местом
SNAP_ALPHA = (0.52, 0.94)    # между чем и чем дышит прозрачность
SNAP_BLEED = 48          # на сколько снимок может вылезти за край полароида, пока едет в слот (px)
MARKER_FONTS = ["Marker Felt", "Ink Free", "Segoe Print", "Comic Sans MS"]   # чем пишем подпись
CLIP_W = 22.0            # ширина скрепки (px сцены)
CLIP_L = 66.0            # длина скрепки
CLIP_OVERHANG = 8.0      # на сколько изгиб скрепки выступает за угол стопки листов
CLIP_WIRE = 3.2          # толщина проволоки
CLIP_HIT = 14.0          # толщина зоны наведения/клика вокруг проволоки
CLIP_FIT = 26.0          # на сколько вглубь нахлёста должна влезать скрепка
CLIP_MIN_AREA = 900.0    # нахлёст меньше этой площади (px^2) — скрепку ставить некуда
CLIP_MIN_ANGLE = 35.0    # слишком острые и слишком тупые углы нахлёста не подходят
CLIP_MAX_ANGLE = 160.0
CLIP_MIN_GRIP = 0.45     # какая доля скрепки должна лежать на нахлёсте, иначе место не годится
CLIP_JITTER = 9.0        # разброс угла скрепки (градусы), у каждой пары свой
CLIP_TIME = 0.22         # сколько скрепка заезжает на карточки / съезжает с них
CLIP_SLIDE = CLIP_L * 0.7    # откуда она заезжает (px вдоль своей оси, наружу от нахлёста)
FLY_MIN = 0.45           # минимальное время пролёта камеры при загрузке доски (сек)
FLY_MAX = 1.2            # максимальное (далёкие точки и большая смена зума)
DIE_TIME = 0.34          # сколько карточка поднимается над доской и гаснет при удалении
DIE_LIFT = 2.4           # на какую «высоту» она взлетает (1.0 — как в руке)

PIN_Y = 14               # высота булавки от верха карточки
PAD = 50                 # запас вокруг тени под размытие
TEXT_FLAGS = (Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignTop.value
              | Qt.TextFlag.TextWordWrap.value)
CAPTION_FLAGS = (Qt.AlignmentFlag.AlignHCenter.value | Qt.AlignmentFlag.AlignVCenter.value
                 | Qt.TextFlag.TextWordWrap.value)


# ---------- вспомогательное ----------
_shadow_cache = {}


def bake_shadow(w, h, blur, grow, peak):
    """Тень с гауссоподобным спадом. Слои рисуются от внешнего к внутреннему,
    прозрачность каждого подобрана так, чтобы суммарная плотность росла по smoothstep
    до peak. Ошибку округления альфы копим и компенсируем следующим слоем."""
    img = QImage(int(w + 2 * PAD), int(h + 2 * PAD), QImage.Format.Format_ARGB32_Premultiplied)
    img.fill(0)
    p = QPainter(img)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    p.setPen(Qt.PenStyle.NoPen)
    base = QRectF(PAD, PAD, w, h)
    steps = max(8, int(blur * 3))
    actual = 0.0
    for i in range(steps):
        t = (i + 1) / steps
        cover = peak * t * t * (3 - 2 * t)
        a = max(0.0, 1 - (1 - cover) / (1 - actual))
        aq = round(255 * a)
        actual = 1 - (1 - actual) * (1 - aq / 255)
        inflate = grow + blur * (1 - i / (steps - 1))
        r = 3 + inflate * 0.6
        p.setBrush(QColor(0, 0, 0, aq))
        p.drawRoundedRect(base.adjusted(-inflate, -inflate, inflate, inflate), r, r)
    p.end()
    return QPixmap.fromImage(img)


def shadow_levels(w, h):
    """Набор теней от 'карточка лежит' (резкая, тёмная) до 'высоко в воздухе'
    (широкая, бледная). Кэшируем по размеру: у всех полароидов он один."""
    key = (int(w), int(h))
    if key not in _shadow_cache:
        n = SHADOW_LEVELS
        levels = []
        for i in range(n):
            u = i / (n - 1)
            levels.append(bake_shadow(w, h, 2.5 + 19 * u, 6 * u, 0.62 - 0.30 * u))
        _shadow_cache[key] = levels
    return _shadow_cache[key]


def make_cork(size=256):
    """Бесшовная пробковая текстура из случайных крапинок."""
    img = QImage(size, size, QImage.Format.Format_ARGB32_Premultiplied)
    img.fill(QColor("#a9774a"))
    p = QPainter(img)
    p.setPen(Qt.PenStyle.NoPen)
    rnd = random.Random(7)
    palette = [(70, 40, 20), (210, 160, 105), (120, 75, 40), (235, 190, 135)]
    for _ in range(2600):
        x, y = rnd.uniform(0, size), rnd.uniform(0, size)
        r = rnd.uniform(0.6, 2.4)
        p.setBrush(QColor(*rnd.choice(palette), rnd.randint(25, 70)))
        for dx in (-size, 0, size):          # заворачиваем края, чтобы плитка стыковалась
            for dy in (-size, 0, size):
                p.drawEllipse(QPointF(x + dx, y + dy), r, r)
    p.end()
    return QPixmap.fromImage(img)


def draw_pin(p, x, y, hot=False, glow=(255, 170, 80)):
    p.setPen(Qt.PenStyle.NoPen)
    if hot:                                    # подсветка: свечение цвета выбранной нитки
        r_, g_, b_ = glow
        gr = QRadialGradient(QPointF(x, y), 14)
        gr.setColorAt(0.0, QColor((r_ + 255) // 2, (g_ + 255) // 2, (b_ + 255) // 2, 210))
        gr.setColorAt(0.55, QColor(r_, g_, b_, 110))
        gr.setColorAt(1.0, QColor(r_, g_, b_, 0))
        p.setBrush(gr)
        p.drawEllipse(QPointF(x, y), 14, 14)
    r = 7.5 if hot else 6.5
    p.setBrush(QColor(0, 0, 0, 80))
    p.drawEllipse(QPointF(x + 2, y + 3), r, r)
    g = QRadialGradient(QPointF(x - 2, y - 2), 9)
    g.setColorAt(0.0, QColor("#ffd0c8" if hot else "#ff9a8f"))
    g.setColorAt(0.45, QColor("#e53935" if hot else "#c62828"))
    g.setColorAt(1.0, QColor("#6d0000"))
    p.setBrush(g)
    p.drawEllipse(QPointF(x, y), r, r)


def draw_held_pin(p, h, squash=1.0):
    """Булавка с центром в (0, 0) на высоте h: 0 — воткнута (как на карточке), 1 — висит в центре меню."""
    k = (1.0 + 0.23 * h) * squash
    p.setPen(Qt.PenStyle.NoPen)
    p.setBrush(QColor(0, 0, 0, 80))
    p.drawEllipse(QPointF(2 + 3 * h, 3 + 5 * h), 6.5 * k, 6.5 * k)
    p.save()
    p.translate(0, -9 * max(0.0, h - 1.0))           # замах перед уколом
    p.scale(k, k)
    g = QRadialGradient(QPointF(-2, -2), 9)
    g.setColorAt(0.0, QColor("#ff9a8f"))
    g.setColorAt(0.45, QColor("#c62828"))
    g.setColorAt(1.0, QColor("#6d0000"))
    p.setBrush(g)
    p.drawEllipse(QPointF(0, 0), 6.5, 6.5)
    p.restore()


class FlyPin(QGraphicsItem):
    """Булавка из центра меню: стоит на месте, пока карточка подлетает под неё, и прикалывает её."""

    def __init__(self, zoom):
        super().__init__()
        self.zoom = zoom
        self.k = 0.0
        self.setAcceptedMouseButtons(Qt.MouseButton.NoButton)
        self.advance_to(0.0)

    def boundingRect(self):
        return QRectF(-30, -30, 60, 60)

    def advance_to(self, k):
        self.k = k
        u = ease_in_out(min(1.0, k * FLY_TIME / MENU_CLOSE))     # от экранного размера меню к размеру на доске
        self.setScale((1.0 - u) / self.zoom + u)
        self.update()

    def paint(self, p, option, widget=None):
        k = self.k
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        h, squash = 1.0, 1.0
        if k >= 0.84:                                             # воткнулась
            v = (k - 0.84) / 0.16
            h, squash = 0.0, 1.0 - 0.18 * math.sin(v * math.pi)
            p.setPen(QPen(QColor(60, 30, 10, int(150 * (1.0 - v))), 2.0))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawEllipse(QPointF(0, 0), 7 + 16 * v, 7 + 16 * v)  # кольцо от укола
        elif k >= 0.75:                                           # удар вниз
            h = 1.9 * (1.0 - ((k - 0.75) / 0.09) ** 2)
        elif k >= 0.58:                                           # замах
            h = 1.0 + 0.9 * ease_in_out((k - 0.58) / 0.17)
        draw_held_pin(p, h, squash)


def hand_font(size):
    f = QFont()
    f.setFamilies(["Ink Free", "Segoe Print", "Comic Sans MS"])
    f.setPointSize(size)
    return f


def marker_font(size):
    f = QFont()
    f.setFamilies(MARKER_FONTS)
    f.setPointSize(size)
    f.setBold(True)
    return f


paper_dialog.setup(hand_font, marker_font)


def news_font(size, bold=False):
    f = QFont()
    f.setFamilies(["Georgia", "Times New Roman", "Cambria"])
    f.setPointSize(size)
    f.setBold(bold)
    return f


# ---------- скрепки: геометрия ----------
# Все листы — выпуклые четырёхугольники, поэтому нахлёст двух карточек считаем отсечением
# Сазерленда — Ходжмана. Вершины нахлёста, лежащие на контуре ВЕРХНЕЙ карточки, — это и есть
# места для скрепки: углы верхней карточки, заехавшие на нижнюю, и точки, где грани пересекаются.
def _cross(a, b, p):
    """(b-a) x (p-a): больше нуля — точка p слева от a->b (внутри листа при нашем обходе)."""
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def _seg_hit(s, e, a, b):
    ds, de = _cross(a, b, s), _cross(a, b, e)
    t = ds / (ds - de)
    return (s[0] + (e[0] - s[0]) * t, s[1] + (e[1] - s[1]) * t)


def poly_clip(subject, clip):
    """Пересечение двух выпуклых многоугольников (обход у обоих одинаковый)."""
    out = list(subject)
    for i in range(len(clip)):
        a, b = clip[i], clip[(i + 1) % len(clip)]
        inp, out = out, []
        if not inp:
            break
        s = inp[-1]
        for e in inp:
            e_in, s_in = _cross(a, b, e) >= 0, _cross(a, b, s) >= 0
            if e_in:
                if not s_in:
                    out.append(_seg_hit(s, e, a, b))
                out.append(e)
            elif s_in:
                out.append(_seg_hit(s, e, a, b))
            s = e
    return out


def poly_area(pts):
    return abs(sum(pts[i][0] * pts[(i + 1) % len(pts)][1] - pts[(i + 1) % len(pts)][0] * pts[i][1]
                   for i in range(len(pts)))) / 2


def dedup_poly(pts, eps=0.6):
    out = []
    for p in pts:
        if not out or math.hypot(p[0] - out[-1][0], p[1] - out[-1][1]) > eps:
            out.append(p)
    while len(out) > 1 and math.hypot(out[0][0] - out[-1][0], out[0][1] - out[-1][1]) <= eps:
        out.pop()
    return out


def in_convex(poly, p, tol=0.5):
    n = len(poly)
    for i in range(n):
        a, b = poly[i], poly[(i + 1) % n]
        length = math.hypot(b[0] - a[0], b[1] - a[1])
        if length > 1e-9 and _cross(a, b, p) / length < -tol:
            return False
    return True


def dist_seg(p, a, b):
    abx, aby = b[0] - a[0], b[1] - a[1]
    l2 = abx * abx + aby * aby
    t = 0.0 if l2 < 1e-12 else max(0.0, min(1.0, ((p[0] - a[0]) * abx + (p[1] - a[1]) * aby) / l2))
    return math.hypot(p[0] - (a[0] + abx * t), p[1] - (a[1] + aby * t))


def dist_poly(p, poly):
    return min(dist_seg(p, poly[i], poly[(i + 1) % len(poly)]) for i in range(len(poly)))


def find_clip_spots(top, bottom):
    """Куда можно поставить скрепку на верхний лист top, лежащий на нижнем bottom
    (оба — списки (x, y) в координатах сцены). Возвращает [(вершина, направление внутрь нахлёста,
    'corner' | 'cross')]: 'corner' — угол верхней карточки лежит на нижней, 'cross' — грани
    пересекаются и скрепка садится на внешний угол стопки."""
    if (max(p[0] for p in top) < min(p[0] for p in bottom) or min(p[0] for p in top) > max(p[0] for p in bottom)
            or max(p[1] for p in top) < min(p[1] for p in bottom)
            or min(p[1] for p in top) > max(p[1] for p in bottom)):
        return []
    lap = dedup_poly(poly_clip(top, bottom))
    if len(lap) < 3 or poly_area(lap) < CLIP_MIN_AREA:
        return []
    spots, n = [], len(lap)
    for i, v in enumerate(lap):
        if dist_poly(v, top) > 1.0:                      # нужны только вершины на видимом контуре верхнего листа
            continue
        p, q = lap[i - 1], lap[(i + 1) % n]
        lp, lq = math.hypot(p[0] - v[0], p[1] - v[1]), math.hypot(q[0] - v[0], q[1] - v[1])
        if lp < 1e-6 or lq < 1e-6:
            continue
        u1 = ((p[0] - v[0]) / lp, (p[1] - v[1]) / lp)
        u2 = ((q[0] - v[0]) / lq, (q[1] - v[1]) / lq)
        ang = math.degrees(math.acos(max(-1.0, min(1.0, u1[0] * u2[0] + u1[1] * u2[1]))))
        if not CLIP_MIN_ANGLE <= ang <= CLIP_MAX_ANGLE:
            continue
        bx, by = u1[0] + u2[0], u1[1] + u2[1]
        bl = math.hypot(bx, by)
        if bl < 1e-6:
            continue
        d = (bx / bl, by / bl)                           # биссектриса угла нахлёста — вдоль неё ляжет скрепка
        if not in_convex(lap, (v[0] + d[0] * CLIP_FIT, v[1] + d[1] * CLIP_FIT)):
            continue                                     # нахлёст слишком узкий — скрепка не поместится
        corner = min(math.hypot(v[0] - c[0], v[1] - c[1]) for c in top) < 1.5
        score = _grip_score(lap, v, d)
        if score < CLIP_MIN_GRIP:
            continue                                     # скрепка в основном висит мимо нижнего листа — не цепляет
        spots.append((v, d, "corner" if corner else "cross", score + (0.0 if corner else 0.1)))
    return spots


def _grip_score(lap, v, d):
    """Какая доля проволоки скрепки лежит на нахлёсте (то есть реально зажимает оба листа)."""
    over, under = clip_wire_points()
    th = math.atan2(d[0], -d[1])
    c, s = math.cos(th), math.sin(th)
    pts = over + under
    inside = sum(1 for x, y in pts if in_convex(lap, (v[0] + c * x - s * y, v[1] + s * x + c * y), 0.0))
    return inside / len(pts)


def best_clip_spot(top, bottom, seed=""):
    """Одно самое удачное место для скрепки на паре листов (или None). Угол слегка «гуляет» —
    у каждой пары свой, но стабильный (зависит от seed), чтобы скрепка не выглядела линеечной."""
    spots = find_clip_spots(top, bottom)
    if not spots:
        return None
    v, d, kind, _ = max(spots, key=lambda s: s[3])
    j = math.radians(random.Random(seed).uniform(-CLIP_JITTER, CLIP_JITTER))
    c, s = math.cos(j), math.sin(j)
    return v, (c * d[0] - s * d[1], s * d[0] + c * d[1]), kind


def card_poly(card):
    """Контур карточки в координатах сцены (с учётом наклона и подъёма)."""
    return [(pt.x(), pt.y()) for pt in (card.mapToScene(QPointF(0, 0)), card.mapToScene(QPointF(card.w, 0)),
                                        card.mapToScene(QPointF(card.w, card.h)),
                                        card.mapToScene(QPointF(0, card.h)))]


# ---------- скрепки: форма и отрисовка ----------
def _arc_pts(cx, cy, r, t0, t1, n=14):
    return [(cx + r * math.cos(t0 + (t1 - t0) * i / n), cy + r * math.sin(t0 + (t1 - t0) * i / n))
            for i in range(n + 1)]


def clip_wire_points():
    """Проволока скрепки «Гем» по центру линии. Начало координат — угол стопки, ось y смотрит
    наружу, изгиб скрепки торчит за угол. Возвращает (верхняя часть, нижняя часть): верхняя
    лежит НА листах, нижняя — ПОД ними и выглядывает только за краем стопки."""
    w, ln = CLIP_W, CLIP_L
    a, b = 0.29 * w, 0.68 * w
    rb, rs = (w - a) / 2, (b - a) / 2
    cxb, cyb = (w + a) / 2, ln - rb
    cxs, cys = (a + b) / 2, 0.30 * w + rs
    over = [(0.0, 0.50 * ln), (0.0, w / 2)]
    over += _arc_pts(w / 2, w / 2, w / 2, math.pi, 2 * math.pi)[1:]
    over += [(w, cyb)]
    over += _arc_pts(cxb, cyb, rb, 0.0, math.pi / 2)[1:]
    under = _arc_pts(cxb, cyb, rb, math.pi / 2, math.pi)
    under += [(a, cys)]
    under += _arc_pts(cxs, cys, rs, math.pi, 2 * math.pi)[1:]
    under += [(b, 0.62 * ln)]
    dx, dy = -w / 2, -(ln - CLIP_OVERHANG)
    return [(x + dx, y + dy) for x, y in over], [(x + dx, y + dy) for x, y in under]


DRAFT = "Черновик"       # папка, куда пишется безымянная доска
AUTOSAVE_MS = 20000      # как часто автосохранять, мс

class ClipShapes:
    pass


_clip_cache = {}


def clip_shapes():
    s = _clip_cache.get("s")
    if s is not None:
        return s

    def to_path(pts):
        path = QPainterPath(QPointF(*pts[0]))
        for q in pts[1:]:
            path.lineTo(QPointF(*q))
        return path

    def stroke(path, width):
        st = QPainterPathStroker()
        st.setWidth(width)
        st.setCapStyle(Qt.PenCapStyle.RoundCap)
        st.setJoinStyle(Qt.PenJoinStyle.RoundJoin)
        return st.createStroke(path)

    s = ClipShapes()
    over, under = clip_wire_points()
    s.over, s.under = to_path(over), to_path(under)
    full = to_path(over + under[1:])
    s.hit = stroke(full, CLIP_HIT)                       # зона наведения и клика
    s.wire = full                                        # осевая линия проволоки: по ней рисуем пунктирную «призрачную» скрепку
    s.bounds = full.boundingRect().adjusted(-14, -14, 14, 14)
    _clip_cache["s"] = s
    return s


def local_vec(tr, dx, dy):
    """Вектор (dx, dy) в координатах сцены -> тот же вектор в локальных координатах предмета."""
    res = tr.inverted()
    inv = res[0] if isinstance(res, tuple) else res
    return (inv.m11() * dx + inv.m21() * dy, inv.m12() * dx + inv.m22() * dy)


def draw_wire(p, path, k, hl, hot=False):
    """Стальная проволока: тёмная кромка, корпус, блик со стороны света. k — затемнение."""
    p.setBrush(Qt.BrushStyle.NoBrush)

    def pen(rgb, w, a=255):
        return QPen(QColor(int(rgb[0] * k), int(rgb[1] * k), int(rgb[2] * k), a), w,
                    Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)

    if hot:                                              # наведён курсор — тёплое свечение
        p.setPen(QPen(QColor(255, 214, 110, 125), 8.0, Qt.PenStyle.SolidLine,
                      Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.drawPath(path)
    p.setPen(pen((84, 90, 101), CLIP_WIRE + 0.8))
    p.drawPath(path)
    p.setPen(pen((171, 178, 190), CLIP_WIRE - 0.5))
    p.drawPath(path)
    p.save()
    p.translate(hl[0] * 0.35, hl[1] * 0.35)
    p.setPen(pen((218, 223, 231), 1.5))
    p.drawPath(path)
    p.translate(hl[0] * 0.5, hl[1] * 0.5)
    p.setPen(pen((255, 255, 255), 0.7, 215))
    p.drawPath(path)
    p.restore()


class ClipSlot:
    """Одно возможное место скрепки: пунктирный силуэт и зона наведения (всё в координатах сцены)."""

    def __init__(self, top, bottom, v, d, kind):
        self.top, self.bottom, self.kind = top, bottom, kind
        self.v, self.d = QPointF(*v), QPointF(*d)
        self.theta = math.degrees(math.atan2(d[0], -d[1]))    # локальная ось +y смотрит наружу, от нахлёста
        tr = QTransform()
        tr.translate(v[0], v[1])
        tr.rotate(self.theta)
        sh = clip_shapes()
        self.wire = tr.map(sh.wire)
        self.hit = tr.map(sh.hit)


# ---------- тень ----------
class Shadow(QGraphicsItem):
    """Отдельный элемент под карточкой. Высоту (lift 0..1) переводим в плавную
    смесь двух соседних запечённых теней."""

    OFFX = 0.0           # на сколько тень сдвинута вправо и укорочена слева (у листа с рваным краем левый край не ровный)

    def __init__(self, card):
        super().__init__()
        self.card = card
        self.levels = []
        self.lift = 0.0
        self.setAcceptedMouseButtons(Qt.MouseButton.NoButton)
        self.rebuild()

    def rebuild(self):
        self.prepareGeometryChange()
        w, h = self.card.w, self.card.h
        self.levels = shadow_levels(w - self.OFFX, h)
        self.setTransformOriginPoint(w / 2 + PAD, PIN_Y + PAD)

    def boundingRect(self):
        return QRectF(0, 0, self.card.w + 2 * PAD, self.card.h + 2 * PAD)

    def _hole(self):
        """Нижние карточки, скреплённые с этой скрепкой: тень верхней на них не падает."""
        c = self.card
        if not c.clips:
            return None
        z = c.zValue()
        hole = None
        for cl in c.clips:
            if cl.dead:
                continue
            o = cl.other if cl.owner is c else cl.owner
            if o.zValue() >= z or not o.isVisible():     # тень и так лежит под вышестоящими
                continue
            if hole is None:
                hole = QPainterPath()
            hole.addPolygon(self.mapFromItem(o, QRectF(0, 0, o.w, o.h)))
            hole.closeSubpath()
        return hole

    def paint(self, p, option, widget=None):
        hole = self._hole()
        if hole is not None:
            full = QPainterPath()
            full.addRect(self.boundingRect())
            p.setClipPath(full.subtracted(hole), Qt.ClipOperation.IntersectClip)
        f = max(0.0, min(1.0, self.lift)) * (len(self.levels) - 1)
        i = min(int(f), len(self.levels) - 2)
        t = f - i
        base = self.effectiveOpacity()           # учитываем появление и затемнение в режиме фокуса
        off = QPointF(self.OFFX, 0.0)
        p.setOpacity(base * (1.0 - t))
        p.drawPixmap(off, self.levels[i])
        if t > 0.001:
            p.setOpacity(base * t)
            p.drawPixmap(off, self.levels[i + 1])


# ---------- карточки ----------
class Card(QGraphicsObject):
    """База карточки. Физика (пружина наклона + подъём) живёт только пока тащим
    и ~полсекунды после отпускания, потом таймер останавливается."""

    moved = Signal()   # пригодится для ниток на следующем этапе
    kind = ""          # тип карточки для фильтра поиска: note / news / photo
    fly_from = None    # откуда карточка вылетает (точка сцены), пока летит из меню
    die_into = None    # куда улетает при удалении (точка сцены) — ведро в меню
    _fly_pin = None    # булавка, которая ждёт карточку, летящую из меню

    def search_text(self):
        return ""

    def __init__(self, w, h):
        super().__init__()
        self.w, self.h = w, h
        self.rest = random.uniform(-3.0, 3.0)   # угол, в котором карточка "висит" в покое
        self.ang, self.vel = self.rest, 0.0
        self.lift = 0.0
        self.vx = 0.0
        self.dragging = False
        self.threading = False   # тянем нитку от булавки
        self.pin_hot = False     # курсор над булавкой
        self.pin_snap = False    # к этой булавке сейчас магнитится чужая нитка
        self.threads = []
        self.clips = []                   # скрепки, которыми карточка прицеплена к другим
        self.carried = False              # карточку везёт за собой другая (скреплены)
        self.gofs = QPointF()             # смещение от общего наклона/подъёма скреплённой связки
        self._pivot = None                # вокруг чьей булавки качается связка
        self._followers = []              # кого мы тащим за собой, пока держим эту карточку
        self.uid = uuid.uuid4().hex[:8]   # постоянный id (для сохранения ниток)
        self.dim = 0.0                    # затемнение в режиме фокуса (0..1)
        self.appear = 1.0                 # проявление "призрака" при перетаскивании файла
        self.focusing = False             # эта карточка сейчас включила режим фокуса
        self.falling = False              # идёт анимация падения новой карточки
        self.fall = 0.0
        self.fall_delay = 0.0
        self.fall_offset = 0.0            # на сколько карточка сейчас выше своего места
        self.dying = False                # идёт анимация удаления: карточка уже не участвует в логике доски
        self.die_t = 0.0
        self.die_l0 = 0.0
        self._final_pos = QPointF()
        self._press_scene = QPointF()
        self._hold = QTimer(self)         # удержание без движения => режим фокуса
        self._hold.setSingleShot(True)
        self._hold.setInterval(HOLD_MS)
        self._hold.timeout.connect(self._hold_done)
        self._grab = QPointF()
        self._last_x = 0.0
        self.shadow = Shadow(self)
        self.clock = QElapsedTimer()
        self.timer = QTimer(self)
        self.timer.setInterval(16)
        self.timer.setTimerType(Qt.TimerType.PreciseTimer)   # без этого на Windows кадры идут через раз — рывки
        self.timer.timeout.connect(self._tick)
        self.editing_on = False           # в карточке печатают: она «в руке» — приподнята и выпрямлена
        self._reshadow_t = QTimer(self)   # при наборе тень пересобираем не на каждую строку, а когда затихли
        self._reshadow_t.setSingleShot(True)
        self._reshadow_t.setInterval(140)
        self._reshadow_t.timeout.connect(self._reshadow_now)
        self.setTransformOriginPoint(w / 2, PIN_Y)
        self.setRotation(self.rest)
        self.setCursor(Qt.CursorShape.OpenHandCursor)
        self.setAcceptHoverEvents(True)
        # при сдвиге доски карточка только едет: готовую картинку переиспользуем, а не рисуем заново
        self.setCacheMode(ITEM_CACHE_MODE)

    def paint_pin(self, p):
        if self.fly_from is None:                    # пока летит из меню, булавка отдельно ждёт на месте
            draw_pin(p, self.w / 2, PIN_Y, self.pin_hot or self.pin_snap, self.pin_glow())

    def drop_fly_pin(self):
        pin, self._fly_pin = self._fly_pin, None
        if pin is not None and pin.scene() is not None:
            pin.scene().removeItem(pin)

    # позиция булавки в координатах сцены (она же центр вращения — не двигается при наклоне)
    def pin_pos(self):
        return self.pos() + QPointF(self.w / 2, PIN_Y)

    def boundingRect(self):
        return QRectF(-1, -1, self.w + 2, self.h + 2)

    def _sync(self):
        """Подгоняем тень под карточку. Свет всегда слева-сверху, поэтому смещение
        тени считаем в координатах сцены и не крутим вместе с карточкой."""
        d = SHADOW_NEAR + (SHADOW_FAR - SHADOW_NEAR) * self.lift
        s = self.shadow
        base = self.pos() + QPointF(0, self.fall_offset)     # тень лежит на доске, пока карточка падает
        s.setPos(base - QPointF(PAD, PAD) + QPointF(d * 0.7, d))
        if s.rotation() != self.rotation():          # setRotation/setScale инвалидируют область даже при том же значении
            s.setRotation(self.rotation())
        if s.scale() != self.scale():
            s.setScale(self.scale())
        s.lift = self.lift
        s.update()
        for c in self.clips:
            c.sync()

    def _tick(self):
        dt = min(self.clock.restart() / 1000.0, 0.05)
        if dt <= 0:
            return
        active = self.dragging or self.carried
        lifted = active or (self.editing_on and not self.clips)    # печатают — карточка «в руке»
        if active:
            x = self.pos().x() - self.gofs.x()      # без смещения связки, иначе наклон «слышит» сам себя
            inst = (x - self._last_x) / dt
            self._last_x = x
            self.vx += (inst - self.vx) * 0.3
            tilt = max(-TILT_MAX, min(TILT_MAX, self.vx * TILT_PER_SPEED))
            target = self.rest + tilt
        elif lifted:
            target = 0.0                             # и выпрямлена
        else:
            target = self.rest
        # демпфированная пружина на угол
        acc = SPRING_K * (target - self.ang) - SPRING_C * self.vel
        self.vel += acc * dt
        self.ang += self.vel * dt
        # плавный подъём / опускание
        goal = 1.0 if lifted else 0.0
        self.lift += (goal - self.lift) * min(1.0, dt * LIFT_SPEED)
        if self.appear < 1.0:
            self.appear = min(1.0, self.appear + dt * 7.0)
            self.setOpacity(self.appear)
            self.shadow.setOpacity(self.appear)
        busy = self.tick_extra(dt)                   # у наследников своя анимация (фото ныряет в слот досье)

        settled = False
        if (not active and not busy and abs(self.ang - target) < 0.03
                and abs(self.vel) < 0.3 and abs(self.lift - goal) < 0.005):
            self.ang, self.vel, self.lift = target, 0.0, goal
            self.timer.stop()
            settled = True
        self.setRotation(self.ang)
        self.setScale(1.0 + LIFT_SCALE * self.lift)
        if settled:                                  # улеглись — связка ровно на своих местах
            self.reset_group_offset()
            self._pivot = None
        else:
            self._group_correct()
        self._sync()

    def tick_extra(self, dt):
        """Дополнительная покадровая анимация наследника. True — ей ещё нужен таймер."""
        return False

    def on_uid(self):
        """Постоянный id выдали заново (загрузка доски): всё, что от него зависит, считаем снова."""

    def _wake(self):
        if not self.timer.isActive():
            self.clock.restart()
            self.timer.start()

    def set_editing(self, on):
        """Пока в карточке печатают, она «в руке»: поднимается над доской и выпрямляется
        (скреплённая со скрепками остаётся на месте — связку не шатаем)."""
        if on == self.editing_on:
            return
        self.editing_on = on
        sc = self.scene()
        if on and sc is not None and not self.clips and not self.falling:
            z = sc.bump_z()                          # текст не должен прятаться под соседями
            self.setZValue(z)
            self.shadow.setZValue(z - 0.5)
        if not on and self._reshadow_t.isActive():
            self._reshadow_t.stop()
            self._reshadow_now()
        if not self.falling and sc is not None:
            self._wake()

    def reshadow(self):
        """Тень под новый размер: пока печатают, откладываем до паузы (печёт её долго), иначе сразу."""
        if self.editing_on:
            self._reshadow_t.start()
        else:
            self.shadow.rebuild()

    def _reshadow_now(self):
        self.shadow.rebuild()
        self._sync()

    def mousePressEvent(self, e):
        if e.button() != Qt.MouseButton.LeftButton or self.falling:
            e.ignore()
            return
        if self._near_pin(e.pos()):          # клик по булавке — тянем нитку
            self.threading = True
            self.set_pin_hot(True)
            self.scene().begin_thread(self)
            e.accept()
            return
        sc = self.scene()
        sc.hints.set([], None)                       # пока таскаем — подсказки про скрепки не нужны
        group = sc.clip_group(self)                  # скреплённые карточки едут вместе с этой
        for c in group:
            c.reset_group_offset()                   # остатки болтанки от прошлого раза
            c._pivot = self
        self._followers = [c for c in group if c is not self]
        self.dragging = True
        self._grab = e.scenePos() - self.pos()
        self._last_x = self.pos().x()
        self.vx = 0.0
        self._press_scene = e.scenePos()
        self._hold.start()                           # не двигаешь ~треть секунды => фокус на цепочке
        for c in sorted(group, key=lambda c: c.zValue()):    # вся связка наверх, порядок наложения сохраняется
            z = sc.bump_z()
            c.setZValue(z)
            c.shadow.setZValue(z - 0.5)
            for cl in c.clips:
                cl.sync()
        # чужие нитки уходят под связку, что в руке; свои остаются сверху
        low = min(c.zValue() for c in group) - 0.95          # ниже связки и её теней, но выше остальных карточек
        for t in sc.threads:
            t.setZValue(THREAD_Z if t.a in group or t.b in group else low)
        self.setCursor(Qt.CursorShape.ClosedHandCursor)
        self.clock.restart()
        self.timer.start()
        for f in self._followers:                    # ведомые тоже «поднимаются» и качаются заодно
            f.carried = True
            f.vx = 0.0
            f._last_x = f.pos().x()
            f.clock.restart()
            f.timer.start()
        e.accept()

    def mouseMoveEvent(self, e):
        if self.threading:
            self.scene().update_preview(e.scenePos())
            return
        if self.dragging:
            d = e.scenePos() - self._press_scene
            if self._hold.isActive() and math.hypot(d.x(), d.y()) > 8:
                self._hold.stop()                    # начал таскать — это не удержание
            new = e.scenePos() - self._grab
            delta = new - self.pos()
            self.setPos(new)
            for f in self._followers:                # скреплённые сдвигаются на столько же
                f.setPos(f.pos() + delta)
                f._sync()
                f.moved.emit()
            self._sync()
            self.moved.emit()
            self.scene().mark_dirty()

    def _restore_threads(self):
        sc = self.scene()
        if sc is not None:
            for t in sc.threads:
                t.setZValue(THREAD_Z)

    def mouseReleaseEvent(self, e):
        if self.threading:
            self.threading = False
            self.set_pin_hot(False)
            self.scene().finish_thread(e.scenePos())
            return
        self._hold.stop()
        if self.focusing:
            self.focusing = False
            self.scene().end_focus()
        was_dragging = self.dragging
        self.dragging = False
        if was_dragging:
            self._restore_threads()
        self.setCursor(Qt.CursorShape.OpenHandCursor)
        group = [self] + self._followers
        self.release_group()
        if was_dragging:                             # отпустил — нитки качнулись (у всей связки)
            seen = set()
            for c in group:
                for t in c.threads:
                    if t not in seen:
                        seen.add(t)
                        t.start_wobble(0.9)

    def _near_pin(self, pos):
        return math.hypot(pos.x() - self.w / 2, pos.y() - PIN_Y) <= 12

    def set_pin_hot(self, v):
        if self.pin_hot != v:
            self.pin_hot = v
            self.update()

    def set_pin_snap(self, v):
        if self.pin_snap != v:
            self.pin_snap = v
            self.update()

    # --- появление: карточка падает на доску и шлёпается ---
    def start_drop(self, delay=0.0):
        self._final_pos = QPointF(self.pos())
        self.fall, self.fall_delay = 0.0, delay
        self.falling = True
        self.lift = 1.0
        self.ang = self.rest + random.uniform(-9.0, 9.0)   # прилетает чуть перекошенной
        self.vel = 0.0
        self.fall_offset = DROP_HEIGHT
        self.setRotation(self.ang)
        self.setScale(1.0 + LIFT_SCALE)
        self.setPos(self._final_pos - QPointF(0, DROP_HEIGHT))
        self.setOpacity(0.0)
        self.shadow.setOpacity(0.0)
        if delay > 0:
            self.setVisible(False)
            self.shadow.setVisible(False)
        self._sync()
        self.scene().animate(self)

    def start_death(self):
        """Карточка уже выброшена из логики доски; остаётся только красиво улететь."""
        self.dying = True
        if self.dragging:
            self._restore_threads()
        self.die_t, self.die_l0 = 0.0, self.lift
        if self.die_into is not None:
            self._die_start = (self.pos() + QPointF(self.w / 2, self.h / 2), self.rotation())
            z = self.scene().bump_z()                   # в ведро летит поверх соседей
            self.setZValue(z)
            self.shadow.setZValue(z - 0.5)
        self.dragging = self.carried = self.threading = False
        self.set_pin_hot(False)
        self.set_pin_snap(False)
        self.setEnabled(False)
        self.setAcceptedMouseButtons(Qt.MouseButton.NoButton)    # события уходят к тому, что лежит под ней
        self.setAcceptHoverEvents(False)
        self.unsetCursor()

    # --- появление из меню: подлетает под булавку, и та её прикалывает ---
    def start_fly(self, src, arc, zoom):
        self._final_pos = QPointF(self.pos())
        self.fall, self.fall_delay = 0.0, 0.0
        self.falling = True
        self.fly_from, self._fly_arc = QPointF(src), arc
        self._fly_pin = FlyPin(zoom)
        self._fly_pin.setPos(self.pin_pos())
        self._fly_pin.setZValue(self.zValue() + 0.5)
        self.scene().addItem(self._fly_pin)
        self.update()
        self._fly_step(0.0)
        self.scene().animate(self)

    def _place(self, center, scale):
        """Ставим карточку так, чтобы её середина при этом масштабе оказалась в center."""
        pin = center - QPointF(0, (self.h / 2 - PIN_Y) * scale)
        self.setScale(scale)
        self.setPos(pin - QPointF(self.w / 2, PIN_Y))

    def _fly_step(self, dt):
        self.fall = min(1.0, self.fall + dt / FLY_TIME)
        k = self.fall
        if k < 1.0:
            if k < 0.75:                                # летит к булавке
                p = ease_in_out(k / 0.75)
                end = self._final_pos + QPointF(self.w / 2, self.h / 2)
                c = self.fly_from + (end - self.fly_from) * p - QPointF(0, math.sin(p * math.pi) * self._fly_arc)
                self.lift = math.sin(p * math.pi)
                self.ang = self.rest + (1.0 - p) * 12.6
                self._place(c, 0.35 + 0.65 * p)
            else:                                       # прикалывают: сжимается вокруг булавки, та не сдвигается
                self.lift, self.ang = 0.0, self.rest
                self.setPos(self._final_pos)
                self.setScale(1.0 - math.sin((k - 0.75) * 4 * math.pi) * 0.04)
            self.setRotation(self.ang)
            self._fly_pin.advance_to(k)
            self._sync()
            self.moved.emit()
            return True
        self.falling, self.fly_from = False, None
        self.drop_fly_pin()                             # дальше булавку рисует сама карточка
        self.lift, self.ang = 0.0, self.rest
        self.vel = random.choice((-1, 1)) * random.uniform(70.0, 120.0)     # качнулась на булавке
        self.setRotation(self.ang)
        self.setScale(1.0)
        self.setPos(self._final_pos)
        self.shadow.setOpacity(1.0 - 0.55 * self.dim)
        self.update()
        self._sync()
        self.moved.emit()
        self.clock.restart()
        self.timer.start()
        return False

    def _trash_step(self, dt):
        self.die_t = min(1.0, self.die_t + dt / MENU_CLOSE)
        e = ease_in_out(self.die_t)
        c0, r0 = self._die_start
        self.setRotation(r0 + 57.3 * e)
        self._place(c0 + (self.die_into - c0) * e, max(0.001, 1.0 - e))
        self.shadow.setOpacity(1.0 - e)
        self._sync()
        return self.die_t < 1.0

    def step(self, dt):
        if self.fly_from is not None and not self.dying:
            return self._fly_step(dt)
        if self.dying and self.die_into is not None:
            return self._trash_step(dt)
        if self.dying:
            self.die_t = min(1.0, self.die_t + dt / DIE_TIME)
            k = self.die_t
            e = 1.0 - (1.0 - k) ** 3                      # резко отрывается от доски, к концу замедляется
            self.lift = self.die_l0 + (DIE_LIFT - self.die_l0) * e
            f = max(0.0, (k - 0.25) / 0.75)
            op = 1.0 - f * f * (3.0 - 2.0 * f)            # первую четверть держится, дальше гаснет
            self.setScale(1.0 + LIFT_SCALE * self.lift)
            self.setOpacity(op)
            self.shadow.setOpacity(op * (1.0 - 0.55 * self.dim))
            self._sync()                                  # тень уезжает всё дальше, как от поднятой карточки
            return k < 1.0
        if self.fall_delay > 0:
            self.fall_delay -= dt
            if self.fall_delay <= 0:
                self.setVisible(True)
                self.shadow.setVisible(True)
            return True
        self.fall = min(1.0, self.fall + dt / DROP_TIME)
        k = self.fall * self.fall                       # падение ускоряется
        self.fall_offset = DROP_HEIGHT * (1.0 - k)
        self.setPos(self._final_pos - QPointF(0, self.fall_offset))
        self.setOpacity(min(1.0, self.fall * 4.0))
        self.shadow.setOpacity(0.25 + 0.75 * k)         # тень проявляется по мере приближения
        self._sync()
        self.moved.emit()
        if self.fall < 1.0:
            return True
        self.falling = False                            # шлёп: пинок пружине, подъём начинает спадать
        self.fall_offset = 0.0
        self.setOpacity(1.0)
        self.shadow.setOpacity(1.0 - 0.55 * self.dim)
        self.vel = random.choice((-1, 1)) * random.uniform(70.0, 120.0)
        self._sync()
        self.clock.restart()
        self.timer.start()
        return False

    # --- режим фокуса: затемнение ---
    def set_dim(self, v):
        if abs(v - self.dim) > 0.003:
            self.dim = v
            if not self.falling:
                self.shadow.setOpacity(1.0 - 0.55 * v)
            self.update()
            for c in self.clips:
                c.refresh()

    def dim_shape(self):
        return None

    def paint_dim(self, p):
        if self.dim <= 0.003:
            return
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(10, 8, 6, int(170 * self.dim)))
        shape = self.dim_shape()
        if shape is not None:
            p.drawPath(shape)
        else:
            p.drawRoundedRect(QRectF(0.5, 0.5, self.w - 1, self.h - 1), 2, 2)

    def _hold_done(self):
        if self.dragging and self.scene() is not None:
            self.focusing = self.scene().begin_focus(self)

    def pin_glow(self):
        sc = self.scene()
        return THREAD_COLORS[sc.thread_color]["glow"] if sc is not None else (255, 170, 80)

    def to_dict(self):
        # без временного смещения от болтанки связки; пока карточка летит — сохраняем место посадки
        base = self._final_pos if self.falling else self.pos() - self.gofs
        return {"id": self.uid, "pos": [base.x(), base.y()],
                "rest": self.rest, "z": self.zValue()}

    def hoverEnterEvent(self, e):
        sc = self.scene()
        sc.hover_card = self
        sc.refresh_clip_hover(e.scenePos())

    def hoverMoveEvent(self, e):
        if not self.dragging and not self.threading and not self.carried:
            near = self._near_pin(e.pos())
            self.set_pin_hot(near)
            hot = self.scene().refresh_clip_hover(e.scenePos())      # силуэты скрепок и подсветка под курсором
            self.setCursor(Qt.CursorShape.PointingHandCursor if (near or hot is not None)
                           else Qt.CursorShape.OpenHandCursor)

    def hoverLeaveEvent(self, e):
        if not self.threading:
            self.set_pin_hot(False)
        sc = self.scene()
        if sc is not None and sc.hover_card is self:
            sc.hover_card = None
            sc.refresh_clip_hover(None)

    # --- скреплённая связка качается как одно целое ---
    def _group_correct(self):
        """Карточки связки наклоняются и «вырастают» при подъёме каждая вокруг своей булавки, и
        скрепка между ними поехала бы. Поэтому смещаем булавки так, будто вся связка — одно
        жёсткое тело, которое поворачивается и растёт вокруг булавки той карточки, что в руке."""
        pv = self._pivot
        if pv is None or pv is self:
            self.reset_group_offset()
            return
        base = self.pin_pos() - self.gofs
        pp = pv.pin_pos()
        rel = base - pp
        a = math.radians(self.ang - self.rest)
        s = 1.0 + LIFT_SCALE * self.lift
        c, sn = math.cos(a), math.sin(a)
        new = QPointF(pp.x() + s * (c * rel.x() - sn * rel.y()),
                      pp.y() + s * (sn * rel.x() + c * rel.y()))
        ofs = new - base
        if (ofs - self.gofs).manhattanLength() > 0.01:
            self.setPos(self.pos() + ofs - self.gofs)
            self.gofs = ofs
            self.moved.emit()

    def reset_group_offset(self):
        if not self.gofs.isNull():
            self.setPos(self.pos() - self.gofs)
            self.gofs = QPointF()
            self.moved.emit()

    def release_group(self):
        for f in self._followers:
            f.carried = False
        self._followers = []


def _crop_for(pm, aspect):
    """Самый большой кусок пиксмапа по центру с нужными пропорциями (ширина / высота)."""
    W, H = pm.width(), pm.height()
    if W / max(1, H) > aspect:
        cw = H * aspect
        return QRectF((W - cw) / 2, 0, cw, H)
    ch = W / max(1e-6, aspect)
    return QRectF(0, (H - ch) / 2, W, ch)


class InlineText:
    """Ввод прямо на карточке (записка, газета, подпись фото): те же раскладка и каретка, что у досье.
    Наследник даёт: ed_fields, ed_get, ed_put, ed_box, ed_max, ed_multi, ed_rect, ed_origin,
    ed_relayout, ed_finish (и по желанию ed_next, ed_required)."""
    edit = None            # ключ поля, в котором сейчас каретка
    caret = 0
    caret_on = True
    fresh = False          # карточка только что создана пустой: если так и оставили — убираем
    _backup = None
    _blink = None

    def _ed_init(self):
        self._blink = QTimer(self)
        self._blink.setInterval(530)
        self._blink.timeout.connect(self._blink_tick)

    def ed_required(self):
        return True                                           # пустой такая карточка не живёт

    def ed_next(self, k):
        return None                                           # куда уходит Enter из однострочного поля

    def ed_snapshot(self):
        return {k: self.ed_get(k) for k in self.ed_fields()}

    def ed_hit(self, pos):
        for k in self.ed_fields():
            if self.ed_rect(k).adjusted(0, -3, 0, 3).contains(pos):
                return k
        return None

    def ed_pick(self, pos):
        """Поле под точкой, а если мимо всех — ближайшее по вертикали."""
        k = self.ed_hit(pos)
        if k is not None:
            return k
        return min(self.ed_fields(), key=lambda f: abs(self.ed_rect(f).center().y() - pos.y()))

    def ed_caret_at(self, k, pos):
        o = self.ed_origin(k)
        return self.ed_box(k).pos_at(pos.x() - o.x(), pos.y() - o.y())

    def ed_paint_caret(self, p, k, ink):
        if self.edit != k or not self.caret_on:
            return
        o = self.ed_origin(k)
        cx, cy, ch = self.ed_box(k).caret_xy(self.caret)
        p.setPen(QPen(ink, 1.2))
        p.drawLine(QPointF(o.x() + cx, o.y() + cy + 1), QPointF(o.x() + cx, o.y() + cy + ch - 1))

    def begin_edit(self, target=None, caret=None):
        sc = self.scene()
        if sc is None:
            return
        if sc.editing is not None and sc.editing is not self:
            sc.end_edit()
        if sc.editing is not self:
            self._backup = self.ed_snapshot()                 # что было до правки (чтобы пустую правку откатить)
        sc.editing = self
        t = target if target in self.ed_fields() else self.ed_fields()[0]
        self.edit = t
        n = len(self.ed_get(t))
        self.caret = n if caret is None else max(0, min(n, caret))
        self.caret_on = True
        self._blink.start()
        for v in sc.views():                                  # клавиатура должна идти во вьюху, а не в строку поиска
            v.setFocus()
        self.set_editing(True)
        self.ed_relayout()
        self.update()

    def stop_edit(self):
        if self.edit is None:
            return
        self.edit = None
        self._blink.stop()
        self.caret_on = True
        sc = self.scene()
        snap, self._backup = self._backup, None
        fresh, self.fresh = self.fresh, False
        self.ed_finish()                                      # пробелы по краям — долой
        empty = self.ed_required() and not any(self.ed_get(k).strip() for k in self.ed_fields())
        if empty and fresh and sc is not None:                # новую так и оставили пустой — убираем
            self.set_editing(False)
            sc.remove_card(self, True)
            return
        if empty and snap is not None:                        # опустошили старую — возвращаем как была
            for k, v in snap.items():
                self.ed_put(k, v)
            self.ed_finish()
        self.set_editing(False)
        self.ed_relayout()
        self.update()
        if sc is not None and snap is not None and snap != self.ed_snapshot():
            sc.mark_dirty()

    def _blink_tick(self):
        self.caret_on = not self.caret_on
        self.update()

    def _touch(self):
        self.caret_on = True
        self._blink.start()
        self.update()

    def _ed_changed(self):
        self.ed_relayout()
        self._touch()
        if self.scene() is not None:
            self.scene().mark_dirty()

    def key_press(self, e):
        t = self.edit
        if t is None:
            return
        K = Qt.Key
        key, mods = e.key(), e.modifiers()
        shift = bool(mods & Qt.KeyboardModifier.ShiftModifier)
        ctrl = bool(mods & (Qt.KeyboardModifier.ControlModifier | Qt.KeyboardModifier.MetaModifier))
        text, c = self.ed_get(t), self.caret
        box = self.ed_box(t)
        new = None                                            # (текст, курсор), если поле изменилось
        if key in (K.Key_Return, K.Key_Enter):
            if ctrl:                                          # Ctrl+Enter — закончить ввод
                self.scene().end_edit()
                return
            if self.ed_multi(t):
                new = (text[:c] + "\n" + text[c:], c + 1)
            else:
                nxt = self.ed_next(t)                         # заголовок -> текст, подпись -> конец
                if nxt is None:
                    self.scene().end_edit()
                else:
                    self.begin_edit(nxt, 0)
                return
        elif key in (K.Key_Tab, K.Key_Backtab):
            order = self.ed_fields()
            if len(order) > 1:
                step = -1 if (key == K.Key_Backtab or shift) else 1
                self.begin_edit(order[(order.index(t) + step) % len(order)])
            return
        elif key == K.Key_Left:
            self.caret = max(0, c - 1)
            self._touch()
        elif key == K.Key_Right:
            self.caret = min(len(text), c + 1)
            self._touch()
        elif key in (K.Key_Up, K.Key_Down):
            pv = box.move_vertical(c, -1 if key == K.Key_Up else 1)
            self.caret = pv if pv is not None else (0 if key == K.Key_Up else len(text))
            self._touch()
        elif key == K.Key_Home:
            self.caret = 0 if ctrl else box.line_bounds(c)[0]
            self._touch()
        elif key == K.Key_End:
            if ctrl:
                self.caret = len(text)
            else:
                end = box.line_bounds(c)[1]
                self.caret = end - 1 if end > 0 and end <= len(text) and text[end - 1] == "\n" else end
            self._touch()
        elif key == K.Key_Backspace:
            if c > 0:
                new = (text[:c - 1] + text[c:], c - 1)
        elif key == K.Key_Delete:
            if c < len(text):
                new = (text[:c] + text[c + 1:], c)
        elif e.matches(QKeySequence.StandardKey.Paste):
            s = clipboard_text()
            if self.ed_multi(t):
                s = s.replace("\r\n", "\n").replace("\r", "\n")
            else:
                s = s.replace("\r\n", " ").replace("\n", " ").replace("\r", " ")
            s = "".join(ch for ch in s if ch.isprintable() or (ch == "\n" and self.ed_multi(t)))
            if s:
                new = (text[:c] + s + text[c:], c + len(s))
        elif e.matches(QKeySequence.StandardKey.Copy):
            QGuiApplication.clipboard().setText(text)
        else:
            s = e.text()
            if s and not ctrl and s.isprintable():
                new = (text[:c] + s + text[c:], c + len(s))
        if new is not None:
            s2 = new[0][:self.ed_max(t)]
            self.ed_put(t, s2)
            self.caret = min(new[1], len(s2))
            self._ed_changed()

    # --- мышь: клик в текст ставит каретку, клик по бумаге — тащим карточку, двойной клик — начать ввод ---
    def mousePressEvent(self, e):
        if (e.button() == Qt.MouseButton.LeftButton and self.edit is not None and not self.falling
                and not self._near_pin(e.pos())):
            k = self.ed_hit(e.pos())
            if k is not None:
                self.begin_edit(k, self.ed_caret_at(k, e.pos()))
                e.accept()
                return
            self.scene().end_edit()                           # клик по бумаге: ввод закончен, карточку можно тащить
        super().mousePressEvent(e)

    def mouseDoubleClickEvent(self, e):
        if e.button() != Qt.MouseButton.LeftButton:
            super().mouseDoubleClickEvent(e)
            return
        e.accept()
        if self.falling or self._near_pin(e.pos()):
            return
        k = self.ed_pick(e.pos())
        self.begin_edit(k, self.ed_caret_at(k, e.pos()))

    def hoverMoveEvent(self, e):
        super().hoverMoveEvent(e)
        if (self.edit is not None and not self.dragging and not self._near_pin(e.pos())
                and self.ed_hit(e.pos()) is not None):
            self.setCursor(Qt.CursorShape.IBeamCursor)


class PhotoCard(InlineText, Card):
    kind = "photo"
    PHOTO = 196                      # «сторона» фото: площадь кадра ~ PHOTO x PHOTO при любых пропорциях
    # состояние «снимок над фото-местом досье» (значения по умолчанию — на всякий случай до __init__)
    snap = 0.0                       # 0 — обычный полароид, 1 — одна картинка в слоте (пружина: на лету чуть >1)
    snap_v = 0.0                     # скорость этой пружины
    frame_k = 0.0                    # 0 — рамка полароида в полный размер, 1 — рамки нет (двигается по времени)
    _att_t = 0.0                     # сколько уже идёт посадка после отпускания
    snap_to = None                   # досье, к которому снимок хотят примагнитить сейчас (None — отпускаем обратно)
    _snap_dos = None                 # досье, по чьему слоту считается геометрия, пока идёт анимация
    attaching = False                # отпустили над слотом: доезжаем и становимся фото досье
    solid = 0.0                      # 0..1 — перестаём «дышать» и становимся непрозрачными перед посадкой
    _breath = 0.0
    _bleed = 0
    _finishing = False

    @classmethod
    def _dims(cls, image):
        """Размер фото на карточке под пропорции картинки. Пропорции ограничены и округлены до
        0.1, чтобы панорама не давала нелепо широкий полароид (лишнее обрезается по краям), а
        теней под размеры не накапливалось слишком много."""
        r = image.width() / max(1, image.height())
        r = round(max(PHOTO_ASPECT_MIN, min(PHOTO_ASPECT_MAX, r)) * 10) / 10
        k = math.sqrt(r)
        return r, round(cls.PHOTO * k), round(cls.PHOTO / k)

    def __init__(self, image, path=None, missing=False, caption=""):
        r, pw, ph = self._dims(image)
        super().__init__(pw + 24, 28 + ph + PHOTO_CAPTION_H)
        self.pw, self.ph = pw, ph
        self.image_path = Path(path) if path else None   # файл, откуда взята картинка
        self.missing = missing                           # файла нет на диске (потерян)
        # полный кадр держим в памяти только пока у картинки нет файла (вставка из буфера)
        self.image = image if self.image_path is None else None
        iw, ih = image.width(), image.height()           # режем по центру до нужных пропорций
        if iw / max(1, ih) > r:
            cw, ch = max(1, round(ih * r)), ih
        else:
            cw, ch = iw, max(1, round(iw / r))
        crop = image.copy((iw - cw) // 2, (ih - ch) // 2, cw, ch)
        self.pix = QPixmap.fromImage(               # в 2x, чтобы не мылилось при зуме
            crop.scaled(pw * 2, ph * 2, Qt.AspectRatioMode.IgnoreAspectRatio,
                        Qt.TransformationMode.SmoothTransformation))
        self.cap_font = marker_font(13)
        self.cap_box = DossierText(self.cap_font, self.pw, True, True)
        self.caption = ""
        self._ed_init()
        if caption:
            self.set_caption(caption)

    def search_text(self):
        return self.caption

    # --- снимок над фото-местом досье: рамка сужается, картинка влетает в слот и «дышит» ---
    def boundingRect(self):
        b = self._bleed
        return QRectF(-1 - b, -1 - b, self.w + 2 + 2 * b, self.h + 2 + 2 * b)

    def shape(self):                 # зона клика — всегда сам полароид, как бы далеко ни уехала картинка
        path = QPainterPath()
        path.addRect(QRectF(-1, -1, self.w + 2, self.h + 2))
        return path

    def _set_bleed(self, on):
        b = SNAP_BLEED if on else 0
        if b != self._bleed:
            self.prepareGeometryChange()
            self._bleed = b
            # содержимое меняется каждый кадр: перекладывать его в кэш карточки дороже, чем рисовать сразу
            self.setCacheMode(QGraphicsItem.CacheMode.NoCache if on else ITEM_CACHE_MODE)

    def set_snap(self, dos):
        if dos is self.snap_to:
            return
        self.snap_to = dos
        if dos is not None:
            if self.snap <= 0.0:
                self._breath = 0.0
            self._snap_dos = dos
            self._set_bleed(True)
        self._apply_snap_opacity()
        self._wake()

    def begin_attach(self, dos):
        """Отпустили над слотом: дорисовываем втягивание и после этого кладём снимок в досье."""
        dos.incoming = self
        self.attaching = True
        self.solid = 0.0
        self._att_t = 0.0
        self.setAcceptedMouseButtons(Qt.MouseButton.NoButton)
        self.setAcceptHoverEvents(False)
        self.set_snap(dos)
        self._wake()

    def begin_detach(self, dos):
        """Фото сняли с досье: проигрываем втягивание в слот задом наперёд. Начинаем с «одной картинки в слоте»
        (snap=1, рамки нет), дальше та же пружина, что при отлипании от слота, уводит картинку из слота,
        а рамка полароида разрастается вокруг неё."""
        self._snap_dos = dos
        self.snap, self.snap_v, self.frame_k = 1.0, 0.0, 1.0
        self.snap_to = None
        self.attaching = False
        self.solid = 0.0
        self._set_bleed(True)
        self._apply_snap_opacity()
        self._wake()

    def _cancel_attach(self):
        d = self._snap_dos
        if d is not None and d.incoming is self:
            d.incoming = None
        self.attaching = False
        self.solid = 0.0
        self.snap_to = None
        self.shadow.setVisible(True)
        self.setAcceptedMouseButtons(Qt.MouseButton.AllButtons)
        self.setAcceptHoverEvents(True)

    def _restore_opacity(self):
        self.setOpacity(self.appear)
        self.shadow.setOpacity(self.appear * (1.0 - 0.55 * self.dim))

    def _end_snap(self):
        self.snap, self.snap_v, self.frame_k, self.solid, self._snap_dos = 0.0, 0.0, 0.0, 0.0, None
        self._set_bleed(False)
        self.shadow.setVisible(True)
        self._restore_opacity()
        self.update()

    def _apply_snap_opacity(self):
        # тень гаснет вместе с рамкой и проступает только когда картинка вернулась на место под курсором
        sh = (1.0 - smooth01(self.frame_k)) * (1.0 - max(0.0, min(1.0, self.snap)))
        sh *= self.appear * (1.0 - 0.55 * self.dim)
        self.shadow.setVisible(sh > 0.01)                  # невидимую тень не рисуем вовсе
        self.shadow.setOpacity(sh)
        if self.snap_to is None:                      # отлипает: снова полароид, плотный
            self.setOpacity(self.appear)
            return
        lo, hi = SNAP_ALPHA
        breathe = (lo + hi) / 2 + (hi - lo) / 2 * math.cos(self._breath * 2 * math.pi * SNAP_BREATH)
        f = 1.0 - smooth01(self.snap) * (1.0 - breathe)    # дышит, только когда снимок уже в слоте
        f += (1.0 - f) * self.solid                        # перед посадкой — становится плотным
        self.setOpacity(self.appear * f)

    def tick_extra(self, dt):
        on = self.snap_to is not None
        if not on and self.snap <= 0.0 and self.frame_k <= 0.0:
            return False
        if not on and self._snap_dos is not None and self._snap_dos.scene() is None:
            self._end_snap()                                   # досье исчезло, пока фото выезжало из слота: просто полароид
            return False
        if on:
            d = self._snap_dos
            if d is None or d.scene() is None or d.dying:      # досье исчезло из-под руки
                self._cancel_attach()
                on = False
        # картинка едет на пружине: движение плавное и непрерывное, даже если её отпустили на полпути
        w = SNAP_OMEGA * (1.6 if self.attaching else 1.0)
        z = SNAP_ZETA if on else SNAP_ZETA_BACK
        tgt = 1.0 if on else 0.0
        n = int(dt / 0.004) + 1                                # мелкими шагами, чтобы пружина не «взрывалась» на лагах
        h = dt / n
        for _ in range(n):
            self.snap_v += (w * w * (tgt - self.snap) - 2.0 * z * w * self.snap_v) * h
            self.snap += self.snap_v * h
        if not on and self.snap < 0.0:
            self.snap, self.snap_v = 0.0, 0.0
        self._breath += dt
        if on:                                                 # рамка сужается / разрастается по времени, не по пружине
            self.frame_k = min(1.0, self.frame_k + dt / SNAP_FRAME_IN)
        else:
            self.frame_k = max(0.0, self.frame_k - dt / SNAP_FRAME_OUT)
        if self.attaching:
            self._att_t += dt
            self.solid = min(1.0, self.solid + dt / 0.12)
        if not on and self.snap < 0.004 and self.frame_k <= 0.0:   # вернулись в обычный полароид
            self._end_snap()
            return False
        self._apply_snap_opacity()
        self.update()
        arrived = (abs(self.snap - 1.0) < 0.01 and abs(self.snap_v) < 0.4) or self._att_t > 0.45
        if self.attaching and arrived and self.solid >= 1.0 and not self._finishing:
            self._finishing = True
            QTimer.singleShot(0, self._finish_attach)          # уже вне тика
        return True

    def _finish_attach(self):
        self._finishing = False
        dos = self._snap_dos
        if not self.attaching or dos is None or self.scene() is None or dos.scene() is None:
            self._cancel_attach()
            return
        self.attaching = False
        self.snap_to = None
        self.setAcceptedMouseButtons(Qt.MouseButton.AllButtons)
        self.setAcceptHoverEvents(True)
        self._end_snap()                                       # дальше рисует досье: состояние чистое
        dos.attach_photo(self)
        dos.incoming = None

    def _snap_geom(self):
        """Слот досье глазами этого полароида: центр, размеры и поворот в его локальных координатах
        (учитывает и наклон полароида в руке, и наклон самого досье)."""
        d = self._snap_dos
        r = QRectF(DOS_M, DOS_TOP, DOS_SLOT, DOS_SLOT)

        def m(pt):
            return self.mapFromScene(d.mapToScene(pt))
        tl, tr, bl = m(r.topLeft()), m(r.topRight()), m(r.bottomLeft())
        c = QPointF((tr.x() + bl.x()) / 2, (tr.y() + bl.y()) / 2)
        vx, vy = tr.x() - tl.x(), tr.y() - tl.y()
        ux, uy = bl.x() - tl.x(), bl.y() - tl.y()
        return c, math.hypot(vx, vy), math.hypot(ux, uy), math.degrees(math.atan2(vy, vx))

    def _paint_snap(self, p):
        fr = smooth01(self.frame_k)                    # 0 — рамка в полный размер, 1 — осталась одна картинка
        e = max(0.0, self.snap)                        # картинка уезжает в слот и меняет размер
        ct, tw, th, ta = self._snap_geom()
        c0 = QPointF(12 + self.pw / 2, 28 + self.ph / 2)
        cx, cy = c0.x() + (ct.x() - c0.x()) * e, c0.y() + (ct.y() - c0.y()) * e
        sw, sh = self.pw + (tw - self.pw) * e, self.ph + (th - self.ph) * e
        fx, fy = sw / self.pw, sh / self.ph
        src = _crop_for(self.pix, sw / max(1e-6, sh))  # кадр плавно обрезается до квадрата, без растяжения
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        p.save()
        p.translate(cx, cy)                            # дальше рисуем «как обычный полароид», но в сжатом
        p.rotate(ta * e)                               # и довёрнутом до слота виде
        p.scale(fx, fy)
        p.translate(-c0.x(), -c0.y())
        a = 1.0 - fr
        pic = QRectF(12, 28, self.pw, self.ph)
        if a > 0.001:                                  # рамка сужается внутрь, к картинке (одним закрашенным контуром)
            bot = self.h - 28 - self.ph
            ring = QPainterPath()
            ring.setFillRule(Qt.FillRule.OddEvenFill)  # бумага только по краям: под картинкой её нет, и при полупрозрачности ничего не просвечивает
            ring.addRoundedRect(QRectF(12 * fr + 0.5, 28 * fr + 0.5, self.w - 24 * fr - 1,
                                       self.h - bot * fr - 28 * fr - 1), 2, 2)
            ring.addRect(pic)
            p.setPen(QPen(QColor(0, 0, 0, int(45 * a)), 1))
            p.setBrush(QColor("#f4f1ea"))
            p.drawPath(ring)
        p.drawPixmap(pic, self.pix, src)
        if fr > 0.001:                                 # тонкая рамка вокруг снимка — как у фото на досье
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.setPen(QPen(QColor(60, 45, 20, int(170 * fr)), 1.0 / max(0.2, (fx + fy) / 2)))
            p.drawRect(pic)
        if a > 0.001:                                  # подпись и булавка тают вместе с рамкой
            p.setOpacity(p.opacity() * a)
            self._draw_caption(p)
            self.paint_pin(p)
        p.restore()

    def _cap_fit(self):
        self.cap_box.set_text(self.caption)
        cap = PHOTO_CAPTION_H
        if self.caption:
            cap = max(PHOTO_CAPTION_H, math.ceil(self.cap_box.h) + 18)   # длинная подпись растит нижнее поле
        h = 28 + self.ph + cap
        if h != self.h:
            self.prepareGeometryChange()
            self.h = h
            self.setTransformOriginPoint(self.w / 2, PIN_Y)
            self.reshadow()
            self._sync()
        self.update()

    def set_caption(self, text):
        self.caption = text.strip()[:CAPTION_MAX]
        self._cap_fit()
        if self.scene() is not None:
            self.scene().mark_dirty()

    # --- ввод подписи прямо на карточке (см. InlineText) ---
    def ed_fields(self):
        return ["cap"]

    def ed_get(self, k):
        return self.caption

    def ed_put(self, k, s):
        self.caption = s

    def ed_box(self, k):
        return self.cap_box

    def ed_max(self, k):
        return CAPTION_MAX

    def ed_multi(self, k):
        return False                                          # Enter заканчивает ввод; переносит строки сам

    def ed_required(self):
        return False                                          # подпись можно стереть совсем

    def ed_rect(self, k):
        return QRectF(12, 28 + self.ph, self.pw, self.h - 28 - self.ph)

    def ed_origin(self, k):
        r = self.ed_rect(k)
        return QPointF(r.x(), r.y() + max(0.0, (r.height() - self.cap_box.h) / 2))

    def ed_relayout(self):
        self._cap_fit()

    def ed_finish(self):
        self.caption = self.caption.strip()

    def _draw_caption(self, p):
        ink = QColor(22, 24, 32, 235)
        if self.caption:                                      # подпись маркером в нижнем поле
            p.setPen(ink)
            self.cap_box.draw(p, self.ed_origin("cap"))
        elif self.edit == "cap":                              # пока набираешь в пустом поле — бледная подсказка
            p.setFont(self.cap_font)
            p.setPen(QColor(22, 24, 32, 70))
            p.drawText(self.ed_rect("cap"), CAPTION_FLAGS, "Подпись…")
        self.ed_paint_caret(p, "cap", ink)

    def mouseMoveEvent(self, e):
        super().mouseMoveEvent(e)
        if self.dragging and self.scene() is not None:
            self.scene().photo_drag_over(self)                # подсветка фото-места досье под снимком

    def mouseReleaseEvent(self, e):
        was = self.dragging
        super().mouseReleaseEvent(e)
        if was and self.scene() is not None:
            self.scene().photo_drop(self)

    def to_dict(self):
        d = super().to_dict()
        d["type"] = "photo"
        d["caption"] = self.caption
        return d

    def store_image(self, img_dir):
        """Кладёт картинку в images/ доски и возвращает имя файла.
        Файл-источник копируем как есть (без перекодирования), вставку из буфера пишем в PNG.
        Всё идёт через временный файл рядом: оборванная запись не оставит битую картинку под настоящим именем."""
        src = self.image_path
        name = f"{self.uid}{src.suffix.lower() if src is not None else '.png'}"
        dest = img_dir / name
        tmp = img_dir / f"{name}.tmp"
        try:
            if src is not None and src.is_file():
                if src.resolve() != dest.resolve():
                    shutil.copy2(src, tmp)
                    replace_file(tmp, dest)
            elif self.missing:
                return name                  # не затираем ссылку на потерянный файл заглушкой
            else:
                ok = (self.image.save(str(tmp), "PNG") if self.image is not None
                      else self.pix.save(str(tmp), "PNG"))   # крайний случай: исходник пропал
                if not ok:
                    raise OSError(f"не удалось записать {dest}")
                replace_file(tmp, dest)
        finally:
            try:
                tmp.unlink()                 # после удачной подмены его уже нет, после сбоя — убираем огрызок
            except OSError:
                pass
        self.image_path = dest
        self.image = None
        return name

    def paint(self, p, option, widget=None):
        if (self.snap > 0.0 or self.frame_k > 0.0) and self._snap_dos is not None:
            self._paint_snap(p)
            return
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        p.setPen(QPen(QColor(0, 0, 0, 45), 1))
        p.setBrush(QColor("#f4f1ea"))
        p.drawRoundedRect(QRectF(0.5, 0.5, self.w - 1, self.h - 1), 2, 2)
        p.drawPixmap(QRectF(12, 28, self.pw, self.ph), self.pix, QRectF(self.pix.rect()))
        self._draw_caption(p)
        self.paint_pin(p)
        self.paint_dim(p)


class NoteCard(InlineText, Card):
    kind = "note"
    W = 200

    def __init__(self, text):
        super().__init__(self.W, 120)
        self.font_ = hand_font(13)
        self.box = DossierText(self.font_, self.W - 28, True)
        self.text = ""
        self._ed_init()
        self.set_text(text)

    def search_text(self):
        return self.text

    def _fit(self):
        h = max(110, math.ceil(self.box.h) + 50)
        if h != self.h:
            self.prepareGeometryChange()
            self.h = h
            self.setTransformOriginPoint(self.w / 2, PIN_Y)
            self.reshadow()
            self._sync()
        self.update()

    def set_text(self, text):
        self.text = text
        self.box.set_text(text)
        self._fit()
        if self.scene() is not None:
            self.scene().mark_dirty()

    # --- ввод прямо на записке (см. InlineText) ---
    def ed_fields(self):
        return ["text"]

    def ed_get(self, k):
        return self.text

    def ed_put(self, k, s):
        self.text = s

    def ed_box(self, k):
        return self.box

    def ed_max(self, k):
        return NOTE_MAX

    def ed_multi(self, k):
        return True

    def ed_rect(self, k):
        return QRectF(14, 30, self.w - 28, self.h - 36)

    def ed_origin(self, k):
        return QPointF(14, 30)

    def ed_relayout(self):
        self.box.set_text(self.text)
        self._fit()

    def ed_finish(self):
        self.text = self.text.strip()

    def paint(self, p, option, widget=None):
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        g = QLinearGradient(0, 0, 0, self.h)
        g.setColorAt(0, QColor("#f5e7a6"))
        g.setColorAt(1, QColor("#ecd98a"))
        p.setPen(QPen(QColor(0, 0, 0, 40), 1))
        p.setBrush(g)
        p.drawRoundedRect(QRectF(0.5, 0.5, self.w - 1, self.h - 1), 2, 2)
        ink = QColor("#2b2418")
        if self.text:
            p.setPen(ink)
            self.box.draw(p, QPointF(14, 30))
        elif self.edit is not None:                           # пустая записка в режиме ввода: бледная подсказка
            p.setFont(self.font_)
            p.setPen(QColor(43, 36, 24, 80))
            p.drawText(QRectF(14, 30, self.w - 28, 26), TEXT_FLAGS, "Записка…")
        self.ed_paint_caret(p, "text", ink)
        self.paint_pin(p)
        self.paint_dim(p)

    def to_dict(self):
        d = super().to_dict()
        d.update(type="note", text=self.text)
        return d


class NewsCard(InlineText, Card):
    """Газетная вырезка: один крупный заголовок и мелкий текст под ним."""
    kind = "news"
    W = 236

    def __init__(self, headline="", text=""):
        super().__init__(self.W, 140)
        self.head_font = news_font(14, bold=True)
        self.body_font = news_font(8)
        inner = self.W - 28
        self.head_box = DossierText(self.head_font, inner, True)
        self.body_box = DossierText(self.body_font, inner, True)
        self.headline = self.text = ""
        self.edge = QPainterPath()
        self._hh = self._bh = 0
        self._y_body = 30
        self._ed_init()
        self.set_content(headline, text)

    def search_text(self):
        return self.headline + " " + self.text

    def set_content(self, headline, text):
        self.headline, self.text = headline.strip(), text.strip()
        self._relayout()
        if self.scene() is not None:
            self.scene().mark_dirty()

    def _relayout(self):
        self.head_box.set_text(self.headline)
        self.body_box.set_text(self.text)
        ed = self.edit is not None                            # пока печатают, пустые поля тоже занимают место
        self._hh = math.ceil(self.head_box.h) if (self.headline or ed) else 0
        self._bh = math.ceil(self.body_box.h) if (self.text or ed) else 0
        self._y_body = 30 + self._hh + 14 if self._hh else 30
        h = max(100, self._y_body + self._bh + 18)
        if h != self.h or self.edge.isEmpty():
            self.prepareGeometryChange()
            self.h = h
            self.setTransformOriginPoint(self.w / 2, PIN_Y)
            self.edge = self._make_edge()
            self.reshadow()
            self._sync()
        self.update()

    def on_uid(self):
        self.edge = self._make_edge()                         # край завязан на id, а он сменился при загрузке
        self.update()

    def _make_edge(self):
        """Неровный "оторванный" край. Каждая сторона — со своим генератором, завязанным на id карточки:
        после загрузки вырезка выглядит так же, а при наборе край не дёргается, только дорастает."""
        w, h = float(self.W), float(self.h)
        top, right, bot, left = (random.Random(f"{self.uid}|{side}") for side in "trbl")
        pts = [QPointF(x, top.uniform(0, 2.2)) for x in range(0, int(w) + 1, 9)]
        pts += [QPointF(w - right.uniform(0, 2.2), y) for y in range(9, int(h), 9)]
        pts += [QPointF(x, h - bot.uniform(0, 2.2)) for x in range(int(w), -1, -9)]
        ys = list(range(9, int(h), 9))
        lv = [left.uniform(0, 2.2) for _ in ys]
        pts += [QPointF(v, y) for y, v in reversed(list(zip(ys, lv)))]
        path = QPainterPath(pts[0])
        for pt in pts[1:]:
            path.lineTo(pt)
        path.closeSubpath()
        return path

    def to_dict(self):
        d = super().to_dict()
        d.update(type="news", headline=self.headline, text=self.text)
        return d

    def dim_shape(self):
        return self.edge

    # --- ввод прямо на вырезке: заголовок и текст — два поля (см. InlineText) ---
    def ed_fields(self):
        return ["head", "body"]

    def ed_get(self, k):
        return self.headline if k == "head" else self.text

    def ed_put(self, k, s):
        if k == "head":
            self.headline = s
        else:
            self.text = s

    def ed_box(self, k):
        return self.head_box if k == "head" else self.body_box

    def ed_max(self, k):
        return NEWS_HEAD_MAX if k == "head" else NEWS_BODY_MAX

    def ed_multi(self, k):
        return k == "body"

    def ed_next(self, k):
        return "body" if k == "head" else None                # Enter в заголовке — переходим к тексту

    def ed_rect(self, k):
        inner = self.W - 28
        if k == "head":
            return QRectF(14, 30, inner, max(self._hh, 18))
        return QRectF(14, self._y_body, inner, max(self.h - self._y_body - 8, 18))

    def ed_origin(self, k):
        return QPointF(14, 30 if k == "head" else self._y_body)

    def ed_relayout(self):
        self._relayout()

    def ed_finish(self):
        self.headline, self.text = self.headline.strip(), self.text.strip()

    def paint(self, p, option, widget=None):
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        g = QLinearGradient(0, 0, 0, self.h)
        g.setColorAt(0, QColor("#ece8da"))
        g.setColorAt(1, QColor("#dcd7c3"))
        p.setPen(QPen(QColor(0, 0, 0, 55), 1))
        p.setBrush(g)
        p.drawPath(self.edge)
        inner = self.W - 28
        editing = self.edit is not None
        if self._hh:
            hink = QColor("#15130f")
            if self.headline:
                p.setPen(hink)
                self.head_box.draw(p, QPointF(14, 30))
            elif editing:
                p.setFont(self.head_font)
                p.setPen(QColor(21, 19, 15, 70))
                p.drawText(QRectF(14, 30, inner, self._hh + 2), TEXT_FLAGS, "Заголовок")
            self.ed_paint_caret(p, "head", hink)
            y = 30 + self._hh + 4                       # двойная линия под заголовком
            p.setPen(QPen(QColor("#2a2722"), 2.0))
            p.drawLine(QPointF(14, y), QPointF(self.W - 14, y))
            p.setPen(QPen(QColor("#2a2722"), 0.8))
            p.drawLine(QPointF(14, y + 3.5), QPointF(self.W - 14, y + 3.5))
        if self._bh:
            bink = QColor("#2e2b25")
            if self.text:
                p.setPen(bink)
                self.body_box.draw(p, QPointF(14, self._y_body))
            elif editing:
                p.setFont(self.body_font)
                p.setPen(QColor(46, 43, 37, 80))
                p.drawText(QRectF(14, self._y_body, inner, self._bh + 2), TEXT_FLAGS, "Текст мелким шрифтом…")
            self.ed_paint_caret(p, "body", bink)
        self.paint_pin(p)
        self.paint_dim(p)


# ---------- досье ----------
DOS_W = 320
DOS_M = 18                                  # от края карточки до содержимого
DOS_TOP = 30                                # верх содержимого (под булавкой)
DOS_SLOT = 96                               # сторона квадрата под фото
DOS_ROW = 24                                # высота строки ФИО / даты рождения
DOS_X0 = DOS_M + DOS_SLOT + 12              # левый край полей справа от фото
DOS_FW = DOS_W - DOS_M - DOS_X0
DOS_AY = DOS_TOP + DOS_SLOT + 38            # верх области своих полей (под заголовком с кнопкой «+»)
DOS_NAME_W = 84                             # ширина колонки с названием своего поля
DOS_VX = DOS_M + DOS_NAME_W + 8             # левый край колонки со значением
DOS_VAL_W = DOS_W - DOS_M - 16 - DOS_VX     # (справа остаётся место под крестик удаления)
DOS_ROW_PAD = 4
DOS_MAX_FIELDS = 8                          # своих полей на одно досье (ФИО и дата рождения не в счёт)
DOS_AREA_MAX = 240                          # выше область своих полей не растёт: дальше прокрутка внутри
DOS_EMPTY_H = 30                            # высота области, пока полей нет
DOS_BOT = 20
DOS_MIN_H = DOS_AY + DOS_EMPTY_H + DOS_BOT
DOS_HSTEP = 20                              # высота карточки кратна этому: иначе под каждую высоту печётся своя тень
DOS_MAX_NAME = 40
DOS_MAX_VALUE = 500
DOS_FIO = (("surname", "ФАМИЛИЯ", 40), ("name", "ИМЯ", 40),
           ("patronymic", "ОТЧЕСТВО", 40), ("birth", "ДАТА РОЖДЕНИЯ", 24))
DOS_L = Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignVCenter.value
DOS_R = Qt.AlignmentFlag.AlignRight.value | Qt.AlignmentFlag.AlignVCenter.value
DOS_C = (Qt.AlignmentFlag.AlignHCenter.value | Qt.AlignmentFlag.AlignVCenter.value
         | Qt.TextFlag.TextWordWrap.value)
DOS_INK = QColor("#2a2118")
DOS_LAB = QColor("#8d3a2b")
DOS_RED = QColor("#b32d24")


def typewriter_font(size):
    f = QFont()
    f.setFamilies(["Courier New", "Consolas", "Lucida Console"])
    f.setStyleHint(QFont.StyleHint.Monospace)
    f.setPointSize(size)
    return f


class DossierText:
    """Раскладка текста одного поля досье (QTextLayout): перенос по ширине или одна строка + позиции курсора."""

    def __init__(self, font, width, wrap, center=False):
        self.font, self.width, self.wrap = font, float(width), wrap
        self.center = center                 # строки по центру (подпись под фоткой)
        self.offs = []                       # сдвиг каждой строки от левого края
        self.min_h = float(QFontMetrics(font).lineSpacing())
        self.lay = None
        self.h = self.min_h
        self.set_text("")

    def set_text(self, text):
        lay = QTextLayout(text.replace("\n", "\u2028"), self.font)     # перевод строки для QTextLayout — U+2028
        opt = QTextOption()
        opt.setWrapMode(QTextOption.WrapMode.WrapAtWordBoundaryOrAnywhere if self.wrap
                        else QTextOption.WrapMode.NoWrap)
        lay.setTextOption(opt)
        lay.beginLayout()
        y = 0.0
        while True:
            line = lay.createLine()
            if not line.isValid():
                break
            line.setLineWidth(self.width if self.wrap else 100000.0)
            line.setPosition(QPointF(0.0, y))
            y += line.height()
        lay.endLayout()
        self.lay = lay
        self.offs = [((self.width - lay.lineAt(i).naturalTextWidth()) / 2 if self.center else 0.0)
                     for i in range(lay.lineCount())]
        self.h = max(y, self.min_h)

    def caret_xy(self, pos):
        """(x, y, высота строки) курсора в координатах поля."""
        if self.lay.lineCount() == 0:
            return (self.width / 2 if self.center else 0.0), 0.0, self.min_h
        line = self.lay.lineForTextPosition(pos)
        if not line.isValid():
            line = self.lay.lineAt(self.lay.lineCount() - 1)
        x = line.cursorToX(pos)
        if isinstance(x, (tuple, list)):
            x = x[0]
        return float(x) + self._off(line), line.y(), line.height()

    def _off(self, line):
        i = line.lineNumber()
        return self.offs[i] if 0 <= i < len(self.offs) else 0.0

    def draw(self, p, o):
        """Рисует текст с левым верхним углом в точке o (цвет — текущее перо)."""
        if not self.center:
            self.lay.draw(p, o)
            return
        for i in range(self.lay.lineCount()):
            self.lay.lineAt(i).draw(p, QPointF(o.x() + self.offs[i], o.y()))

    def pos_at(self, x, y):
        """Позиция курсора под точкой (x, y) в координатах поля."""
        n = self.lay.lineCount()
        if n == 0:
            return 0
        line = self.lay.lineAt(n - 1)
        for i in range(n):
            ln = self.lay.lineAt(i)
            if y < ln.y() + ln.height():
                line = ln
                break
        return line.xToCursor(x - self._off(line))

    def move_vertical(self, pos, d):
        cx, cy, ch = self.caret_xy(pos)
        ty = cy + ch / 2 + d * ch
        if ty < 0 or ty >= self.h:
            return None
        return self.pos_at(cx, ty)

    def line_bounds(self, pos):
        """(начало, конец) строки, в которой стоит курсор."""
        line = self.lay.lineForTextPosition(pos)
        if not line.isValid():
            return 0, 0
        return line.textStart(), line.textStart() + line.textLength()


class DossierRow:
    """Своё поле досье: название и значение (+ их раскладка)."""

    def __init__(self, name="", value="", fonts=None):
        self.name, self.value = name, value
        self.n = DossierText(fonts[0], DOS_NAME_W, True)
        self.v = DossierText(fonts[1], DOS_VAL_W, True)
        self.y = 0.0
        self.h = 0.0


class DossierCard(Card):
    """Бумажное досье: фото, ФИО и дата рождения, до 8 своих полей. Всё рисуется и редактируется прямо на карточке."""
    kind = "dossier"

    def __init__(self):
        super().__init__(DOS_W, DOS_MIN_H)
        self.lab_font = news_font(7, bold=True)
        self.name_font = news_font(8, bold=True)
        self.val_font = typewriter_font(9)
        self.fio = {k: "" for k, _l, _m in DOS_FIO}
        self.fio_boxes = {k: DossierText(self.val_font, DOS_FW, False) for k, _l, _m in DOS_FIO}
        self.fields = []
        self.photo = None                   # прикреплённый PhotoCard: тот же объект, не копия
        self.edit = None                    # что сейчас редактируем: ("fio", ключ) / ("cname", i) / ("cval", i)
        self.caret = 0
        self.caret_on = True
        self.hot = None                     # что подсвечено под курсором: ("tape",) / ("add",) / ("del", i)
        self.slot_hot = False               # над фото-местом держат полароид
        self._dbl_skip = False              # первый щелчок был по скотчу / «+» / крестику: двойной клик правку не включает
        self.incoming = None                # фото, которое прямо сейчас доезжает в слот (второе туда не пускаем)
        self.flash_text = ""
        self.scroll = 0.0
        self.content_h = DOS_EMPTY_H
        self.area_h = DOS_EMPTY_H
        self._blink = QTimer(self)
        self._blink.setInterval(530)
        self._blink.timeout.connect(self._blink_tick)
        self._flash_timer = QTimer(self)
        self._flash_timer.setSingleShot(True)
        self._flash_timer.timeout.connect(self._flash_off)
        self.tape_poly, self.tape_hit = self._tape_shapes()
        self._relayout()

    # --- данные ---
    def search_text(self):
        parts = [*self.fio.values(), *(f"{r.name} {r.value}" for r in self.fields)]
        if self.photo is not None:
            parts.append(self.photo.caption)
        return " ".join(s for s in parts if s)

    def to_dict(self):
        d = super().to_dict()
        d.update(type="dossier", fio=dict(self.fio),
                 fields=[{"name": r.name, "value": r.value} for r in self.fields])
        if self.photo is not None:
            d["photo"] = self.photo.to_dict()          # путь к файлу картинки добавит write_board
        return d

    @classmethod
    def from_dict(cls, d):
        c = cls()
        fio = d.get("fio", {})
        if isinstance(fio, dict):
            for k, _l, m in DOS_FIO:
                c.fio[k] = str(fio.get(k, ""))[:m]
        fields = d.get("fields", [])
        if isinstance(fields, list):
            for f in fields[:DOS_MAX_FIELDS]:
                if isinstance(f, dict):
                    c.fields.append(c._new_row(str(f.get("name", ""))[:DOS_MAX_NAME],
                                               str(f.get("value", ""))[:DOS_MAX_VALUE]))
        c._relayout()
        return c

    def _new_row(self, name="", value=""):
        return DossierRow(name, value, (self.name_font, self.val_font))

    @staticmethod
    def _tape_shapes():
        c = QPointF(DOS_M + 6, DOS_TOP + 6)
        pts = [QPointF(18 - (1.6 if i % 2 else 0.0), -6.5 + i * 3.25) for i in range(5)]       # рваные края ленты
        pts += [QPointF(-18 + (1.6 if i % 2 else 0.0), 6.5 - i * 3.25) for i in range(5)]
        tr = QTransform().translate(c.x(), c.y()).rotate(-42)
        return tr.map(QPolygonF(pts)), tr.map(QPolygonF(QRectF(-22, -10, 44, 20)))

    # --- раскладка и высота ---
    def _relayout(self):
        for k, _l, _m in DOS_FIO:
            self.fio_boxes[k].set_text(self.fio[k])
        y = 0.0
        for r in self.fields:
            r.n.set_text(r.name)
            r.v.set_text(r.value)
            r.y = y
            r.h = max(r.n.h, r.v.h, 16.0) + 2 * DOS_ROW_PAD
            y += r.h
        self.content_h = y if self.fields else float(DOS_EMPTY_H)
        self.area_h = min(self.content_h, float(DOS_AREA_MAX))
        self.scroll = max(0.0, min(self.scroll, self.content_h - self.area_h))
        need = DOS_AY + self.area_h + DOS_BOT
        h = max(DOS_MIN_H, math.ceil(need / DOS_HSTEP) * DOS_HSTEP)
        if h != self.h:
            self.prepareGeometryChange()
            self.h = h
            self.setTransformOriginPoint(self.w / 2, PIN_Y)
            self.reshadow()
            self._sync()
        self.update()

    def _row_top(self, r):
        return DOS_AY + r.y - self.scroll

    def _add_rect(self):
        return QRectF(self.w - DOS_M - 18, DOS_TOP + DOS_SLOT + 14, 18, 18)

    # --- что под курсором ---
    def _hit(self, pos):
        x, y = pos.x(), pos.y()
        if self.photo is not None and self.tape_hit.containsPoint(pos, Qt.FillRule.OddEvenFill):
            return ("tape",)
        for i, (k, _l, _m) in enumerate(DOS_FIO):
            if QRectF(DOS_X0, DOS_TOP + i * DOS_ROW, DOS_FW, DOS_ROW).contains(pos):
                return ("fio", k)
        if self._add_rect().contains(pos):
            return ("add",) if len(self.fields) < DOS_MAX_FIELDS else ("addoff",)
        if DOS_AY <= y < DOS_AY + self.area_h and DOS_M <= x <= self.w - DOS_M:
            for i, r in enumerate(self.fields):
                top = self._row_top(r)
                if top <= y < top + r.h:
                    if x >= self.w - DOS_M - 14:
                        return ("del", i)
                    return ("cname", i) if x < DOS_VX - 4 else ("cval", i)
        return None

    def slot_contains(self, pt, m=SNAP_ENTER):
        return QRectF(DOS_M - m, DOS_TOP - m, DOS_SLOT + 2 * m, DOS_SLOT + 2 * m).contains(pt)

    def set_slot_hot(self, v):
        if self.slot_hot != v:
            self.slot_hot = v
            self.update()

    def flash(self, text):
        self.flash_text = text
        self._flash_timer.start(2200)
        self.update()

    def _flash_off(self):
        self.flash_text = ""
        self.update()

    # --- ввод ---
    def _get(self, t):
        g, k = t
        if g == "fio":
            return self.fio[k]
        r = self.fields[k]
        return r.name if g == "cname" else r.value

    def _put(self, t, s):
        g, k = t
        if g == "fio":
            self.fio[k] = s
        elif g == "cname":
            self.fields[k].name = s
        else:
            self.fields[k].value = s

    def _box(self, t):
        g, k = t
        if g == "fio":
            return self.fio_boxes[k]
        r = self.fields[k]
        return r.n if g == "cname" else r.v

    def _maxlen(self, t):
        g, k = t
        if g == "fio":
            return next(m for key, _l, m in DOS_FIO if key == k)
        return DOS_MAX_NAME if g == "cname" else DOS_MAX_VALUE

    def _order(self):
        o = [("fio", k) for k, _l, _m in DOS_FIO]
        for i in range(len(self.fields)):
            o += [("cname", i), ("cval", i)]
        return o

    def _fio_off(self, k):
        """Насколько сдвинут текст однострочного поля, пока в нём набирают (чтобы курсор был виден)."""
        if self.edit != ("fio", k):
            return 0.0
        return max(0.0, self.fio_boxes[k].caret_xy(self.caret)[0] - DOS_FW + 6)

    def _caret_at(self, t, pos):
        g, k = t
        box = self._box(t)
        if g == "fio":
            return box.pos_at(pos.x() - DOS_X0 + self._fio_off(k), 0)
        r = self.fields[k]
        ox = DOS_M if g == "cname" else DOS_VX
        return box.pos_at(pos.x() - ox, pos.y() - self._row_top(r) - DOS_ROW_PAD)

    def begin_edit(self, target, caret=None):
        sc = self.scene()
        if sc is None:
            return
        if sc.editing is not None and sc.editing is not self:
            sc.end_edit()
        sc.editing = self
        self.set_editing(True)                                # печатаем — карточка поднята и выпрямлена
        self.edit = target
        n = len(self._get(target))
        self.caret = n if caret is None else max(0, min(n, caret))
        self.caret_on = True
        self._blink.start()
        for v in sc.views():                                  # клавиатура должна идти во вьюху, а не в строку поиска
            v.setFocus()
        self._ensure_visible()
        self.update()

    def stop_edit(self):
        self.edit = None
        self._blink.stop()
        self.caret_on = True
        self.set_editing(False)
        self.update()

    def _blink_tick(self):
        self.caret_on = not self.caret_on
        self.update()

    def _touch(self):
        self.caret_on = True
        self._blink.start()
        self._ensure_visible()
        self.update()

    def _ensure_visible(self):
        t = self.edit
        if t is None or t[0] == "fio":
            return
        r = self.fields[t[1]]
        _x, cy, ch = (r.n if t[0] == "cname" else r.v).caret_xy(self.caret)
        top = r.y + DOS_ROW_PAD + cy
        if top < self.scroll:
            self.scroll = top - 2
        elif top + ch > self.scroll + self.area_h:
            self.scroll = top + ch - self.area_h + 2
        self.scroll = max(0.0, min(self.scroll, self.content_h - self.area_h))

    def _changed(self):
        self._relayout()
        self._touch()
        if self.scene() is not None:
            self.scene().mark_dirty()

    def key_press(self, e):
        t = self.edit
        if t is None:
            return
        K = Qt.Key
        key, mods = e.key(), e.modifiers()
        shift = bool(mods & Qt.KeyboardModifier.ShiftModifier)
        ctrl = bool(mods & (Qt.KeyboardModifier.ControlModifier | Qt.KeyboardModifier.MetaModifier))
        text, c = self._get(t), self.caret
        box = self._box(t)
        multi = t[0] != "fio"
        new = None                                            # (текст, курсор), если поле изменилось
        if key in (K.Key_Return, K.Key_Enter):
            if t[0] == "cval" and shift:                      # Shift+Enter — новая строка в значении
                new = (text[:c] + "\n" + text[c:], c + 1)
            else:
                self.scene().end_edit()
                return
        elif key in (K.Key_Tab, K.Key_Backtab):
            order = self._order()
            step = -1 if (key == K.Key_Backtab or shift) else 1
            self.begin_edit(order[(order.index(t) + step) % len(order)])
            return
        elif key == K.Key_Left:
            self.caret = max(0, c - 1)
            self._touch()
        elif key == K.Key_Right:
            self.caret = min(len(text), c + 1)
            self._touch()
        elif key in (K.Key_Up, K.Key_Down):
            if multi:
                p = box.move_vertical(c, -1 if key == K.Key_Up else 1)
                self.caret = p if p is not None else (0 if key == K.Key_Up else len(text))
            else:
                self.caret = 0 if key == K.Key_Up else len(text)
            self._touch()
        elif key == K.Key_Home:
            self.caret = 0 if (ctrl or not multi) else box.line_bounds(c)[0]
            self._touch()
        elif key == K.Key_End:
            if ctrl or not multi:
                self.caret = len(text)
            else:
                end = box.line_bounds(c)[1]
                self.caret = end - 1 if end > 0 and end <= len(text) and text[end - 1] == "\n" else end
            self._touch()
        elif key == K.Key_Backspace:
            if c > 0:
                new = (text[:c - 1] + text[c:], c - 1)
        elif key == K.Key_Delete:
            if c < len(text):
                new = (text[:c] + text[c + 1:], c)
        elif e.matches(QKeySequence.StandardKey.Paste):
            s = clipboard_text()
            if t[0] != "cval":
                s = s.replace("\r\n", " ").replace("\n", " ").replace("\r", " ")
            else:
                s = s.replace("\r\n", "\n").replace("\r", "\n")
            s = "".join(ch for ch in s if ch.isprintable() or ch == "\n")
            if s:
                new = (text[:c] + s + text[c:], c + len(s))
        elif e.matches(QKeySequence.StandardKey.Copy):
            QGuiApplication.clipboard().setText(text)
        else:
            s = e.text()
            if s and not ctrl and s.isprintable():
                new = (text[:c] + s + text[c:], c + len(s))
        if new is not None:
            s2 = new[0][:self._maxlen(t)]
            self._put(t, s2)
            self.caret = min(new[1], len(s2))
            self._changed()

    # --- свои поля ---
    def add_field(self):
        if len(self.fields) >= DOS_MAX_FIELDS:
            return None
        self.fields.append(self._new_row())
        self._relayout()
        self.scroll = max(0.0, self.content_h - self.area_h)
        if self.scene() is not None:
            self.scene().mark_dirty()
        self.begin_edit(("cname", len(self.fields) - 1))
        return self.fields[-1]

    def remove_field(self, i):
        sc = self.scene()
        if sc is not None and sc.editing is self:
            sc.end_edit()
        if 0 <= i < len(self.fields):
            del self.fields[i]
            self.hot = None
            self._relayout()
            if sc is not None:
                sc.mark_dirty()

    def wheel(self, pos, dy):
        """Колесо над областью своих полей листает её, если там есть что листать. True — событие съедено."""
        if self.content_h <= self.area_h + 0.5:
            return False
        if not (DOS_AY <= pos.y() < DOS_AY + self.area_h and 0 <= pos.x() <= self.w):
            return False
        self.scroll = max(0.0, min(self.scroll - dy / 120.0 * 28.0, self.content_h - self.area_h))
        self.update()
        return True

    # --- фотография ---
    def attach_photo(self, photo):
        """Прикрепляет тот же объект PhotoCard (не копию): со сцены он уходит, но живёт здесь со всеми данными."""
        if self.photo is not None or photo is self:
            return False
        sc = self.scene()
        if photo.scene() is not None:
            photo.scene().remove_card(photo)
        self.photo = photo
        self.slot_hot = False
        self.update()
        if sc is not None:
            sc.mark_dirty()
        return True

    def detach_photo(self):
        """Скотч нажат: фото возвращается на доску самостоятельным полароидом справа от досье."""
        ph, sc = self.photo, self.scene()
        if ph is None or sc is None:
            return None
        self.photo = None
        self.hot = None
        self.update()
        center = QPointF(self.pos().x() + self.w + 28 + ph.w / 2, self.pos().y() + DOS_TOP + ph.h / 2)
        sc.add_card(ph, center)                               # без падения сверху: фото само выезжает из слота
        ph.begin_detach(self)
        return ph

    # --- мышь ---
    def mousePressEvent(self, e):
        self._dbl_skip = False
        if e.button() != Qt.MouseButton.LeftButton or self.falling or self._near_pin(e.pos()):
            super().mousePressEvent(e)
            return
        hit = self._hit(e.pos())
        sc = self.scene()
        self._dbl_skip = hit is not None and hit[0] in ("tape", "add", "del")
        if hit is None:                                       # бумага: тащим карточку, а ввод заканчиваем
            if sc.editing is self:
                sc.end_edit()
            super().mousePressEvent(e)
            return
        if hit[0] == "tape":
            self.detach_photo()
        elif hit[0] == "add":
            self.add_field()
        elif hit[0] == "del":
            self.remove_field(hit[1])
        elif hit[0] in ("fio", "cname", "cval"):
            if sc.editing is self:                            # уже печатаем здесь: клик переставляет каретку / поле
                self.begin_edit(hit, self._caret_at(hit, e.pos()))
            else:                                             # иначе одиночный клик — как по бумаге: тащим карточку
                super().mousePressEvent(e)
                return
        e.accept()

    def mouseDoubleClickEvent(self, e):
        """Править поля досье — только двойным кликом (как записку и газету)."""
        if e.button() != Qt.MouseButton.LeftButton or self.falling or self._near_pin(e.pos()):
            super().mouseDoubleClickEvent(e)
            return
        e.accept()
        if self._dbl_skip:                                    # второй щелчок после скотча / «+» / крестика — не правка
            self._dbl_skip = False
            return
        hit = self._hit(e.pos())
        if hit is not None and hit[0] in ("fio", "cname", "cval"):
            self.begin_edit(hit, self._caret_at(hit, e.pos()))
        elif hit is None:                                     # любое место бумаги: правим ближайшее поле, каретка в конце
            self.begin_edit(self._edit_target_at(e.pos()))

    def _edit_target_at(self, pos):
        """Куда попадёт ввод, если дважды щёлкнули по бумаге мимо полей: ближайшее по высоте."""
        x, y = pos.x(), pos.y()
        if not self.fields or y < DOS_TOP + DOS_SLOT + 8:     # верх досье (рядом с фото и ФИО) или своих полей ещё нет
            i = max(0, min(len(DOS_FIO) - 1, int((y - DOS_TOP) // DOS_ROW)))
            return ("fio", DOS_FIO[i][0])
        best, best_d = None, 1e9
        for i, r in enumerate(self.fields):
            top = self._row_top(r)
            if top + r.h <= DOS_AY or top >= DOS_AY + self.area_h:      # строка уехала за край прокрутки
                continue
            d = 0.0 if top <= y < top + r.h else min(abs(y - top), abs(y - top - r.h))
            if d < best_d:
                best, best_d = i, d
        if best is None:
            return ("fio", DOS_FIO[0][0])
        return ("cname", best) if x < DOS_VX - 4 else ("cval", best)

    def hoverMoveEvent(self, e):
        super().hoverMoveEvent(e)
        if self.dragging or self.threading or self.carried or self._near_pin(e.pos()):
            return
        hit = self._hit(e.pos())
        hot = hit if (hit is not None and hit[0] in ("tape", "add", "del")) else None
        if hot != self.hot:
            self.hot = hot
            self.update()
        if hit is not None:
            if hit[0] in ("fio", "cname", "cval"):
                if self.edit is not None:                     # палка-курсор — только пока печатают
                    self.setCursor(Qt.CursorShape.IBeamCursor)
            elif hit[0] == "addoff":
                self.setCursor(Qt.CursorShape.ArrowCursor)
            else:
                self.setCursor(Qt.CursorShape.PointingHandCursor)

    def hoverLeaveEvent(self, e):
        if self.hot is not None:
            self.hot = None
            self.update()
        super().hoverLeaveEvent(e)

    # --- рисование ---
    def paint(self, p, option, widget=None):
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        w, h = self.w, self.h
        paper = QRectF(0.5, 0.5, w - 1, h - 1)
        g = QLinearGradient(0, 0, 0, h)
        g.setColorAt(0, QColor("#f4ecc2"))
        g.setColorAt(1, QColor("#eadca6"))
        p.setPen(QPen(QColor(0, 0, 0, 50), 1))
        p.setBrush(g)
        p.drawRoundedRect(paper, 2, 2)
        rg = QRadialGradient(QPointF(w / 2, h / 2), max(w, h) * 0.72)          # края бумаги пожелтели сильнее
        rg.setColorAt(0.55, QColor(190, 150, 60, 0))
        rg.setColorAt(1.0, QColor(190, 150, 60, 70))
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(rg)
        p.drawRoundedRect(paper, 2, 2)
        p.setPen(QPen(DOS_RED, 1.1))                                            # тонкая красная рамка
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawRect(QRectF(8, 8, w - 16, h - 16))
        self._paint_photo(p)
        for i, (k, label, _m) in enumerate(DOS_FIO):
            y = DOS_TOP + i * DOS_ROW
            p.setFont(self.lab_font)
            p.setPen(DOS_LAB)
            p.drawText(QRectF(DOS_X0, y, DOS_FW, 9), DOS_L, label)
            self._paint_single(p, k, QRectF(DOS_X0, y + 9, DOS_FW, 14))
            p.setPen(QPen(QColor(120, 95, 50, 110), 1))
            p.drawLine(QPointF(DOS_X0, y + DOS_ROW - 0.5), QPointF(DOS_X0 + DOS_FW, y + DOS_ROW - 0.5))
        self._paint_custom(p)
        self.paint_pin(p)
        self.paint_dim(p)

    def _paint_single(self, p, k, rect):
        p.setFont(self.val_font)
        p.setPen(DOS_INK)
        if self.edit != ("fio", k):
            fm = QFontMetrics(self.val_font)
            p.drawText(rect, DOS_L, fm.elidedText(self.fio[k], Qt.TextElideMode.ElideRight, int(rect.width())))
            return
        box = self.fio_boxes[k]
        cx = box.caret_xy(self.caret)[0]
        off = self._fio_off(k)
        p.save()
        p.setClipRect(rect.adjusted(-1, -2, 1, 2))
        box.lay.draw(p, QPointF(rect.left() - off, rect.top()))
        if self.caret_on:
            p.setPen(QPen(DOS_INK, 1.2))
            p.drawLine(QPointF(rect.left() - off + cx, rect.top() + 1), QPointF(rect.left() - off + cx, rect.bottom() - 1))
        p.restore()

    def _paint_photo(self, p):
        slot = QRectF(DOS_M, DOS_TOP, DOS_SLOT, DOS_SLOT)
        if self.photo is None:
            p.setPen(QPen(QColor("#8a7a52"), 1))
            p.setBrush(QColor("#ddd0a4"))
            p.drawRect(slot)
            cx, cy = slot.center().x(), slot.center().y()
            p.setPen(Qt.PenStyle.NoPen)                                         # схематичный силуэт человека
            p.setBrush(QColor("#bfae7c"))
            p.drawEllipse(QPointF(cx, cy - 14), 15, 15)
            body = QPainterPath()
            body.moveTo(cx - 32, slot.bottom() - 0.5)
            body.cubicTo(cx - 32, cy + 6, cx - 16, cy + 3, cx, cy + 3)
            body.cubicTo(cx + 16, cy + 3, cx + 32, cy + 6, cx + 32, slot.bottom() - 0.5)
            body.closeSubpath()
            p.drawPath(body)
            if self.slot_hot:
                p.setPen(QPen(DOS_RED, 1.6, Qt.PenStyle.DashLine))
                p.setBrush(QColor(179, 45, 36, 35))
                p.drawRect(slot.adjusted(1, 1, -1, -1))
        else:
            pm = self.photo.pix                                                 # кадр по центру до квадрата
            s = min(pm.width(), pm.height())
            p.drawPixmap(slot, pm, QRectF((pm.width() - s) / 2, (pm.height() - s) / 2, s, s))
            p.setPen(QPen(QColor(60, 45, 20, 170), 1))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawRect(slot)
            hot = self.hot == ("tape",)
            p.setPen(QPen(QColor(140, 125, 70, 130), 0.8))                      # кусочек скотча на левом верхнем углу
            p.setBrush(QColor(240, 232, 190, 245 if hot else 215))
            p.drawPolygon(self.tape_poly)
            p.save()
            p.translate(DOS_M + 6, DOS_TOP + 6)
            p.rotate(-42)
            p.setPen(QPen(QColor(255, 255, 255, 140), 1))
            p.drawLine(QPointF(-14, -2.5), QPointF(14, -2.5))
            p.restore()
        if self.flash_text:
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(30, 22, 12, 215))
            p.drawRect(slot.adjusted(4, 28, -4, -28))
            p.setFont(self.lab_font)
            p.setPen(QColor("#f4ecc2"))
            p.drawText(slot.adjusted(8, 30, -8, -30), DOS_C, self.flash_text)

    def _paint_custom(self, p):
        y = DOS_TOP + DOS_SLOT + 14
        n = len(self.fields)
        full = n >= DOS_MAX_FIELDS
        p.setFont(self.lab_font)
        p.setPen(DOS_LAB)
        p.drawText(QRectF(DOS_M, y, 130, 18), DOS_L, "ДОПОЛНИТЕЛЬНО")
        p.setPen(QColor(141, 58, 43, 255 if full else 170))
        p.drawText(QRectF(self.w - DOS_M - 66, y, 40, 18), DOS_R, f"{n}/{DOS_MAX_FIELDS}")
        btn = self._add_rect()
        hot = self.hot == ("add",) and not full
        col = QColor(120, 110, 90, 130) if full else DOS_RED                    # лимит — кнопка гаснет
        p.setPen(QPen(col, 1.2))
        p.setBrush(QColor(179, 45, 36, 45) if hot else Qt.BrushStyle.NoBrush)
        p.drawRoundedRect(btn, 3, 3)
        c = btn.center()
        p.drawLine(QPointF(c.x() - 4.5, c.y()), QPointF(c.x() + 4.5, c.y()))
        p.drawLine(QPointF(c.x(), c.y() - 4.5), QPointF(c.x(), c.y() + 4.5))
        p.setPen(QPen(QColor(120, 95, 50, 110), 1, Qt.PenStyle.DotLine))
        p.drawLine(QPointF(DOS_M, DOS_AY - 3), QPointF(self.w - DOS_M, DOS_AY - 3))
        area = QRectF(DOS_M, DOS_AY, self.w - 2 * DOS_M, self.area_h)
        if not self.fields:
            p.setFont(self.name_font)
            p.setPen(QColor(141, 58, 43, 110))
            p.drawText(area, DOS_L, "нет полей — нажми «+»")
        p.save()
        p.setClipRect(area.adjusted(-2, 0, 2, 0))
        p.translate(0, -self.scroll)
        for i, r in enumerate(self.fields):
            self._paint_row(p, i, r)
        p.restore()
        if self.content_h > self.area_h + 0.5:                                  # полоска прокрутки
            th = max(18.0, self.area_h * self.area_h / self.content_h)
            ty = DOS_AY + (self.area_h - th) * self.scroll / (self.content_h - self.area_h)
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(141, 58, 43, 120))
            p.drawRoundedRect(QRectF(self.w - 13.5, ty, 3, th), 1.5, 1.5)

    def _paint_row(self, p, i, r):
        top = DOS_AY + r.y
        ty = top + DOS_ROW_PAD
        for col, box, text, font, ink, hint, ft in (
                (DOS_M, r.n, r.name, self.name_font, DOS_LAB, "название", "cname"),
                (DOS_VX, r.v, r.value, self.val_font, DOS_INK, "значение", "cval")):
            editing = self.edit == (ft, i)
            if text or editing:
                p.setPen(ink)
                box.lay.draw(p, QPointF(col, ty))
            else:
                p.setFont(font)
                ghost = QColor(ink)
                ghost.setAlpha(85)
                p.setPen(ghost)
                p.drawText(QPointF(col, ty + QFontMetrics(font).ascent()), hint)
            if editing and self.caret_on:
                cx, cy, ch = box.caret_xy(self.caret)
                p.setPen(QPen(ink, 1.2))
                p.drawLine(QPointF(col + cx, ty + cy), QPointF(col + cx, ty + cy + ch))
        hot = self.hot == ("del", i)                                            # крестик удаления
        c = QPointF(self.w - DOS_M - 6, ty + 7)
        if hot:
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(179, 45, 36, 45))
            p.drawEllipse(c, 7, 7)
        p.setPen(QPen(QColor(179, 45, 36, 255 if hot else 150), 1.4, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawLine(c + QPointF(-3, -3), c + QPointF(3, 3))
        p.drawLine(c + QPointF(-3, 3), c + QPointF(3, -3))
        p.setPen(QPen(QColor(120, 95, 50, 90), 1, Qt.PenStyle.DotLine))
        p.drawLine(QPointF(DOS_M, top + r.h - 1), QPointF(self.w - DOS_M, top + r.h - 1))


def rope_length(d):
    """Длина нитки при создании: чем дальше булавки, тем меньше относительный запас."""
    return d + ROPE_SLACK + ROPE_SLACK_EXTRA * math.exp(-d / ROPE_SLACK_DIST)


def rope_sag(d, length):
    """Прогиб параболы, длина дуги которой равна length при хорде d (бисекция).
    Изгиб ограничен: прогиб не больше SAG_RATIO от расстояния между булавками. Сблизили карточки —
    нитка не заворачивается в петлю, а просто «укорачивается» (рисуется короче своей длины)."""
    limit = min(SAG_MAX, SAG_RATIO * d)
    if length <= d + 0.01 or limit <= 0.0:
        return 0.0                                    # натянута в струну (или булавки почти слиплись)

    def arc(s):
        if s < 1e-6:
            return d
        return 0.5 * math.sqrt(d * d + 16 * s * s) + d * d / (8 * s) * math.asinh(4 * s / d)

    if arc(limit) <= length:                          # лимит изгиба достигнут — дальше только укорачиваем
        return limit
    lo, hi = 0.0, limit
    for _ in range(26):
        mid = (lo + hi) / 2
        if arc(mid) < length:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


# ---------- нитки ----------
class Thread(QGraphicsItem):
    """Нитка от булавки до булавки: кривая с провисом, цвет и необязательная бирка.
    Статична, пока её не трогают: оживает только на протягивание, дрожь после натяжения
    или броска карточки и подсветку в режиме фокуса."""

    def __init__(self, a, b=None, color="red", label="", length=None):
        super().__init__()
        self.a, self.b = a, b          # b=None — нитка в процессе протягивания
        self.free = a.pin_pos()
        self.length = length           # длина нитки: фиксируется при создании
        self.color_key = color if color in THREAD_COLORS else "red"
        self.label = ""
        self._font = hand_font(10)
        self._lw = self._lh = 0.0      # размер бирки
        self.snapped = False           # у превью конец прилип к чужой булавке
        self.hover = False             # курсор над ниткой
        self.grow = 1.0                # 0..1 — насколько нитка уже протянута
        self.delay = 0.0               # пауза перед протягиванием
        self.wob_t = None              # время дрожи (None — нитка спокойна)
        self.wob_amp = 1.0
        self.dim = 0.0                 # затемнение в режиме фокуса
        self.glow = 0.0                # подсветка цепочки в режиме фокуса
        self.dying = False             # нитку удалили: она втягивается обратно в булавку a
        self._p1 = self._c = self._p2 = QPointF()
        self.path = QPainterPath()
        self._hit = None               # "толстая" область для наведения мышью (строится лениво, см. hit)
        self.setZValue(THREAD_Z)
        self.setAcceptedMouseButtons(Qt.MouseButton.NoButton)
        self.set_label(label)          # внутри вызывает refresh()

    caret = None               # позиция каретки, пока подпись печатают прямо на бирке
    sel = (0, 0)               # выделенный кусок (начало, конец)
    caret_on = True
    _tag = (QPointF(), 0.0)    # где и под каким углом нарисована бирка
    HINT = "Подпись…"

    def set_label(self, text):
        typing = self.caret is not None
        self.label = text[:40] if typing else text.strip()[:40]
        if self.label or typing:
            fm = QFontMetrics(self._font)
            self._lw = fm.horizontalAdvance(self.label or self.HINT) + 16
            self._lh = fm.height() + 6
        else:
            self._lw = self._lh = 0.0
        self.refresh()

    def refresh(self):
        self.prepareGeometryChange()
        p1 = self.a.pin_pos()
        p2 = self.b.pin_pos() if self.b is not None else self.free
        mid = (p1 + p2) / 2
        dist = math.hypot(p2.x() - p1.x(), p2.y() - p1.y())
        if self.b is not None and self.length is None:
            self.length = rope_length(dist)            # длина фиксируется при создании нитки
        rope = self.length if self.b is not None else rope_length(dist)
        sag = rope_sag(dist, rope)                     # растащил карточки — нитка тянется в струну
        if dist > 1e-6:
            ux, uy = (p2.x() - p1.x()) / dist, (p2.y() - p1.y()) / dist
        else:
            ux, uy = 1.0, 0.0
        nx, ny = -uy, ux                               # перпендикуляр к хорде, смотрит вниз
        if ny < 0:
            nx, ny = -nx, -ny
        k = min(1.0, ny / 0.6)                         # вертикальная нитка висит прямо, без бокового изгиба
        sag *= k * k * (3 - 2 * k)
        if self.wob_t is not None:                     # затухающее раскачивание
            sag += (self.wob_amp * (8 + 0.4 * sag) * math.exp(-WOB_DECAY * self.wob_t)
                    * math.sin(2 * math.pi * WOB_FREQ * self.wob_t)
                    * min(1.0, dist / 120.0))               # у сблизившихся булавок дрожь тоже мельче
        # контрольная точка на 2*sag от середины => прогиб в середине = sag
        c = QPointF(mid.x() + nx * sag * 2, mid.y() + ny * sag * 2)
        self._p1, self._c, self._p2 = p1, c, p2
        self.path = QPainterPath(p1)
        self.path.quadTo(c, p2)
        self._hit = None                                 # форма нитки изменилась — область наведения пересоберём по требованию
        self.update()

    @property
    def hit(self):
        """Область наведения нужна только мыши, поэтому строим её при первом обращении,
        а не на каждый сдвиг булавки (обводка пути — самая дорогая часть refresh)."""
        if self._hit is None:
            stroker = QPainterPathStroker()
            stroker.setWidth(14)
            h = stroker.createStroke(self.path)
            if self.label:                               # бирка тоже считается ниткой для наведения
                m = self.path.pointAtPercent(0.5)
                h.addRect(QRectF(m.x() - self._lw / 2, m.y() - self._lh / 2, self._lw, self._lh))
            self._hit = h
        return self._hit

    def _on_moved(self):
        """Карточка шевельнулась: пересчитываем нитку, только если булавки правда сдвинулись
        (дрожь пересчитывается своим step, поэтому её не пропускаем)."""
        if (self.wob_t is None and self.b is not None
                and self.a.pin_pos() == self._p1 and self.b.pin_pos() == self._p2):
            return
        self.refresh()

    # --- анимация ---
    def start_wobble(self, amp=1.0):
        if self.grow < 1.0 or self.scene() is None:
            return
        self.wob_t, self.wob_amp = 0.0, amp
        self.scene().animate(self)

    def start_death(self):
        self.dying = True
        self.delay = 0.0
        self.wob_t = None
        self.hover = False
        self.update()

    def step(self, dt):
        if self.dying:
            self.grow = max(0.0, self.grow - dt / GROW_TIME)   # протягивание задом наперёд: конец едет к a
            self.refresh()
            return self.grow > 0.0
        if self.delay > 0:
            self.delay -= dt
            return True
        if self.grow < 1.0:
            self.grow = min(1.0, self.grow + dt / GROW_TIME)
            if self.grow >= 1.0:                         # дотянулась — "щёлк" и задрожала
                self.wob_t, self.wob_amp = 0.0, 1.3
        elif self.wob_t is not None:
            self.wob_t += dt
            if self.wob_t >= WOB_TIME:
                self.wob_t = None
        self.refresh()
        return self.grow < 1.0 or self.wob_t is not None

    def set_focus(self, dim, glow):
        if abs(dim - self.dim) > 0.003 or abs(glow - self.glow) > 0.003:
            self.dim, self.glow = dim, glow
            self.update()

    def _partial(self, s):
        """Часть кривой от начала до доли s (де Кастельжо для квадратичной кривой)."""
        q1 = self._p1 + (self._c - self._p1) * s
        r = self._c + (self._p2 - self._c) * s
        q2 = q1 + (r - q1) * s
        path = QPainterPath(self._p1)
        path.quadTo(q1, q2)
        return path

    def boundingRect(self):
        m = 14 + max(self._lw, self._lh) / 2
        return self.path.boundingRect().adjusted(-m, -m, m + 2, m + 2)

    def paint(self, p, option, widget=None):
        if self.grow <= 0.0:
            return
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setOpacity(p.opacity() * (1.0 - 0.8 * self.dim))   # в режиме фокуса лишние нитки гаснут
        pal = THREAD_COLORS[self.color_key]
        full = self.grow >= 1.0
        path = self.path if full else self._partial(1 - (1 - self.grow) ** 3)
        solid = self.b is not None or self.snapped
        g = 1.0 if self.hover else self.glow                  # подсветка: наведение или цепочка
        if g > 0.003:
            p.setPen(QPen(QColor(*pal["glow"], int(90 * g)), 9.0,
                          Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            p.drawPath(path)
        p.setPen(QPen(QColor(0, 0, 0, 70 if solid else 40), 3.0,
                      Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawPath(path.translated(3, 5))
        col = QColor(pal["hover"] if g > 0.5 else pal["base"])
        col.setAlpha(255 if solid else 190)
        p.setPen(QPen(col, 2.4 + 1.0 * g, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawPath(path)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(pal["base"]).darker(170))           # узелок у булавки
        p.drawEllipse(path.pointAtPercent(0), 3, 3)
        if solid and full:
            p.drawEllipse(path.pointAtPercent(1), 3, 3)
        if (self.label or self.caret is not None) and full:   # бирка вдоль нитки, текст не вверх ногами
            c = self.path.pointAtPercent(0.5)
            a = self.path.pointAtPercent(0.47)
            b = self.path.pointAtPercent(0.53)
            ang = math.degrees(math.atan2(b.y() - a.y(), b.x() - a.x()))
            if ang > 90:
                ang -= 180
            elif ang < -90:
                ang += 180
            p.save()
            p.translate(c)
            p.rotate(ang)
            r = QRectF(-self._lw / 2, -self._lh / 2, self._lw, self._lh)
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(0, 0, 0, 60))
            p.drawRoundedRect(r.translated(2, 3), 3, 3)
            p.setPen(QPen(QColor(0, 0, 0, 90), 1))
            p.setBrush(QColor("#f3ead0"))
            p.drawRoundedRect(r, 3, 3)
            p.setFont(self._font)
            p.setPen(QColor("#2b2418"))
            self._tag = (c, ang)
            if self.caret is None:
                p.drawText(r, Qt.AlignmentFlag.AlignCenter, self.label)
            else:
                fm = QFontMetrics(self._font)
                x0, top = r.left() + 8, r.top() + 3
                a, b = (x0 + fm.horizontalAdvance(self.label[:i]) for i in self.sel)
                if b > a:
                    p.fillRect(QRectF(a, top, b - a, fm.height()), QColor(120, 150, 200, 100))
                if not self.label:
                    p.setPen(QColor(43, 36, 24, 100))
                p.drawText(QPointF(x0, top + fm.ascent()), self.label or self.HINT)
                if self.caret_on:
                    x = x0 + fm.horizontalAdvance(self.label[:self.caret])
                    p.setPen(QPen(QColor("#2b2418"), 1.2))
                    p.drawLine(QPointF(x, top), QPointF(x, top + fm.height()))
            p.restore()


def _norm(s):
    return s.lower().replace("ё", "е")


def _token_hit(tok, words, text):
    """Слово запроса «похоже» на текст: входит в него, либо чуть отличается от какого-то слова
    (опечатка, другое окончание)."""
    if tok in text:
        return True
    if len(tok) >= 4:
        for w in words:
            if abs(len(w) - len(tok)) <= 2 and difflib.SequenceMatcher(None, tok, w).ratio() >= 0.75:
                return True
            if len(w) > len(tok) and difflib.SequenceMatcher(None, tok, w[:len(tok)]).ratio() >= 0.8:
                return True
    return False


def card_matches(card, tokens):
    if not tokens:                            # пустой запрос: подходит любая карточка (решает фильтр типа)
        return True
    text = _norm(card.search_text())
    if not text:
        return False
    words = re.findall(r"\w+", text)
    return all(_token_hit(t, words, text) for t in tokens)


class FocusFader:
    """Плавно включает и выключает режим фокуса: гасит всё, что не в цепочке."""

    def __init__(self, board):
        self.board = board

    def step(self, dt):
        b = self.board
        move = dt / 0.2
        if b.focus_t < b.focus_target:
            b.focus_t = min(b.focus_target, b.focus_t + move)
        else:
            b.focus_t = max(b.focus_target, b.focus_t - move)
        t = b.focus_e = b.focus_t * b.focus_t * (3 - 2 * b.focus_t)     # smoothstep
        for c in b.cards:
            c.set_dim(0.0 if c in b.focus_cards else t)
        for th in b.threads:
            inside = th in b.focus_threads
            th.set_focus(0.0 if inside else t, t if inside else 0.0)
        b.update()
        for v in b.views():                   # фон закэширован во вьюхе, а он темнеет вместе с фокусом
            v.resetCachedContent()
        alive = abs(b.focus_t - b.focus_target) > 1e-4
        if not alive and b.focus_target == 0.0:
            b.focus_cards, b.focus_threads = set(), set()
        return alive


# ---------- скрепки ----------
class ClipItem(QGraphicsItem):
    """Половинка скрепки на сцене. Верхняя лежит над карточками и ловит клик (снять скрепку),
    нижняя спрятана под карточками и видна только там, где выглядывает за край стопки."""

    def __init__(self, clip, upper):
        super().__init__()
        self.clip, self.upper = clip, upper
        if upper:
            self.setAcceptHoverEvents(True)
            self.setAcceptedMouseButtons(Qt.MouseButton.LeftButton)
            self.setCursor(Qt.CursorShape.PointingHandCursor)
        else:
            self.setAcceptedMouseButtons(Qt.MouseButton.NoButton)
        self.setCacheMode(ITEM_CACHE_MODE)   # то же, что у карточек

    def boundingRect(self):
        return clip_shapes().bounds

    def shape(self):
        return clip_shapes().hit if self.upper else QPainterPath()

    def hoverEnterEvent(self, e):
        self.clip.hot = True
        self.clip.refresh()

    def hoverLeaveEvent(self, e):
        self.clip.hot = False
        self.clip.refresh()

    def mousePressEvent(self, e):
        if self.upper and e.button() == Qt.MouseButton.LeftButton:
            sc, clip = self.scene(), self.clip
            QTimer.singleShot(0, lambda: sc.remove_clip(clip, True))    # убираем уже после обработки клика
            e.accept()
        else:
            e.ignore()

    def paint(self, p, option, widget=None):
        c = self.clip
        sh = clip_shapes()
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        k = 1.0 - 0.65 * c.dim()                             # в режиме фокуса скрепка темнеет вместе с карточками
        tr = self.transform()
        hl = local_vec(tr, -0.7, -0.9)                       # свет слева-сверху, как у теней карточек
        path = sh.over if self.upper else sh.under
        if self.upper:
            ox, oy = local_vec(tr, 2.0, 3.0)                 # скрепка сидит на листе, тень у неё всегда одна и та же
            alphas = ((6.8, 20), (4.6, 38))
        else:
            ox, oy = local_vec(tr, 1.2, 1.8)
            alphas = ((4.6, 36),)
        p.save()
        p.translate(ox, oy)
        p.setBrush(Qt.BrushStyle.NoBrush)
        for w, a in alphas:
            p.setPen(QPen(QColor(0, 0, 0, a), w, Qt.PenStyle.SolidLine,
                          Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.drawPath(path)
        p.restore()
        draw_wire(p, path, k if self.upper else k * 0.8, hl, c.hot)


class Clip:
    """Скрепка, которая держит две карточки. Положение хранится в системе координат верхней
    карточки (owner), поэтому при любом её движении скрепка едет вместе с ней."""

    def __init__(self, owner, other, pos, ang, kind="cross"):
        self.owner, self.other = owner, other
        self.pos, self.ang = QPointF(pos), float(ang)
        self.kind = kind if kind in ("cross", "corner") else "cross"
        self.hot = False
        self.dead = False
        self.t = 1.0                  # 0..1 — прищёлкивание при установке
        self.delay = 0.0
        self.over = ClipItem(self, True)
        self.under = ClipItem(self, False)
        self._sync_key = None         # что применили в прошлый раз: повторный sync с тем же результатом пропускаем
        self.dying = False            # скрепку сняли: она съезжает с карточек и пропадает

    def dim(self):
        return min(self.owner.dim, self.other.dim)

    def refresh(self):
        self.over.update()
        self.under.update()

    def sync(self):
        if self.dead:
            return
        o, b = self.owner, self.other
        tr = QTransform(o.sceneTransform())
        tr.translate(self.pos.x(), self.pos.y())
        tr.rotate(self.ang)
        if self.t < 1.0:                                     # заезжает на листы (или съезжает с них) вдоль своей оси
            k = 1.0 - (1.0 - self.t) ** 3                    # у цели тормозит; при снятии — то же задом наперёд
            tr.translate(0.0, CLIP_SLIDE * (1.0 - k))        # локальная +y смотрит наружу, от нахлёста
        zo, zb = o.zValue(), b.zValue()
        vis = self.delay <= 0 and o.isVisible() and b.isVisible()
        op = min(1.0, self.t * 4.0)
        key = (tr.m11(), tr.m12(), tr.m21(), tr.m22(), tr.dx(), tr.dy(), zo, zb, vis, op)
        if key == self._sync_key:                            # скрепку синхронят обе её карточки и не раз за кадр
            return
        self._sync_key = key
        self.over.setTransform(tr)
        self.under.setTransform(tr)
        zh, zl = max(zo, zb), min(zo, zb)
        self.over.setZValue(zh + 0.25)                       # над верхней карточкой, но под следующей
        # на внешнем углу стопки нижняя проволока уходит под оба листа; на угле верхнего листа —
        # лежит на нижнем, под верхним
        self.under.setZValue(zl - 0.75 if self.kind == "cross" else zl + 0.25)
        for it in (self.over, self.under):
            if it.isVisible() != vis:
                it.setVisible(vis)
            if abs(it.opacity() - op) > 1e-3:
                it.setOpacity(op)

    def start_death(self):
        self.dying = True
        self.hot = False
        for it in (self.over, self.under):               # пока уезжает — не ловит мышь
            it.setAcceptedMouseButtons(Qt.MouseButton.NoButton)
            it.setAcceptHoverEvents(False)
            it.unsetCursor()
        self.refresh()

    def step(self, dt):
        if self.dead:
            return False
        if self.dying:
            self.t = max(0.0, self.t - dt / CLIP_TIME)
            self.sync()
            return self.t > 0.0
        if self.delay > 0:
            self.delay -= dt
            self.sync()
            return True
        self.t = min(1.0, self.t + dt / CLIP_TIME)
        self.sync()
        return self.t < 1.0


def _dashed(color, width, seg=3.6):
    pen = QPen(color, width)
    pen.setDashPattern([seg / width, seg / width])
    pen.setCapStyle(Qt.PenCapStyle.FlatCap)
    return pen


class ClipHints(QGraphicsItem):
    """Пунктирные силуэты скрепок над карточкой под курсором. Мышь не ловит — наведение и клик
    разбирают карточка и вид, поэтому курсор может спокойно ездить по самому силуэту."""

    def __init__(self):
        super().__init__()
        self.slots, self.hot, self._key = [], None, None
        self._rect = QRectF()
        self.setZValue(THREAD_Z + 10)
        self.setAcceptedMouseButtons(Qt.MouseButton.NoButton)

    def set(self, slots, hot):
        key = (tuple((id(s.top), id(s.bottom), round(s.v.x(), 1), round(s.v.y(), 1)) for s in slots),
               slots.index(hot) if hot is not None else -1)
        if key == self._key:
            return
        self._key = key
        self.prepareGeometryChange()
        self.slots, self.hot = slots, hot
        rect = QRectF()
        for s in slots:
            rect = rect.united(s.wire.boundingRect())
        self._rect = rect.adjusted(-12, -12, 12, 12) if slots else QRectF()
        self.update()

    def boundingRect(self):
        return self._rect

    def shape(self):
        return QPainterPath()

    def paint(self, p, option, widget=None):
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setBrush(Qt.BrushStyle.NoBrush)                         # проволока — открытая линия, заливки у неё нет
        for s in self.slots:
            if s is self.hot:                                     # подсветка: тёплое свечение и яркий пунктир
                p.setPen(QPen(QColor(255, 214, 110, 95), 8.0, Qt.PenStyle.SolidLine,
                              Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
                p.drawPath(s.wire)
                p.setPen(_dashed(QColor(0, 0, 0, 130), CLIP_WIRE + 1.2, 5.0))
                p.drawPath(s.wire)
                p.setPen(_dashed(QColor(255, 247, 215), CLIP_WIRE - 0.6, 5.0))
                p.drawPath(s.wire)
            else:                                                 # тёмная подложка + светлый пунктир читаются и на пробке, и на бумаге
                p.setPen(_dashed(QColor(0, 0, 0, 120), CLIP_WIRE + 1.2, 5.0))
                p.drawPath(s.wire)
                p.setPen(_dashed(QColor(255, 255, 255, 235), CLIP_WIRE - 0.6, 5.0))
                p.drawPath(s.wire)


# ---------- сцена и вид ----------
class Board(QGraphicsScene):
    dirtyChanged = Signal()   # изменилось состояние "есть несохранённые правки"

    def __init__(self):
        super().__init__(-20000, -20000, 40000, 40000)
        self.under = []                                # painter'ы дополнений «под карточками»
        self.setItemIndexMethod(QGraphicsScene.ItemIndexMethod.NoIndex)
        self.tile = make_cork()
        self._z = 1
        self.cards = []
        self.threads = []
        self.clips = []
        self.preview = None
        self.snap_target = None   # карточка, к булавке которой сейчас магнитится превью
        self.hover_card = None
        self.hover_thread = None
        self.dirty = False
        self.loading = False      # во время загрузки правки не считаются изменениями
        self.thread_color = "red"   # цвет следующей нитки
        self._anims = set()                  # что сейчас анимируется (карточки, нитки, фокус)
        self._dying = set()                  # уже удалённое из логики, но ещё доигрывающее анимацию (карточки, нитки, скрепки)
        self._anim_clock = QElapsedTimer()
        self._anim_timer = QTimer(self)      # крутится только пока есть что анимировать
        self._anim_timer.setInterval(16)
        self._anim_timer.setTimerType(Qt.TimerType.PreciseTimer)
        self._anim_timer.timeout.connect(self._anim_tick)
        self.fader = FocusFader(self)
        self.focus_cards, self.focus_threads = set(), set()
        self.focus_target = 0.0
        self.focus_t = 0.0                   # 0..1 — насколько включён режим фокуса
        self.focus_e = 0.0                   # то же, со сглаживанием
        self.search_cards = None             # None — поиск выключен, иначе множество найденных карточек
        self.hints = ClipHints()             # пунктирные силуэты скрепок над карточкой под курсором
        self.editing = None                  # досье, в поле которого сейчас печатают
        self._slot_hot = None                # досье, чьё фото-место подсвечено полароидом в руке
        self.addItem(self.hints)

    def mark_dirty(self):
        if not self.loading and not self.dirty:
            self.dirty = True
            self.dirtyChanged.emit()

    def reset_dirty(self):
        self.dirty = False
        self.dirtyChanged.emit()

    def clear_all(self):
        for o in list(self._dying):                  # недоигранные анимации удаления дорезаем сразу
            self._reap(o)
        if self.preview is not None:
            self.removeItem(self.preview)
            self.preview = None
        for t in list(self.threads):
            self.remove_thread(t)
        for c in list(self.cards):
            self.remove_card(c)
        self.hints.set([], None)
        self.hover_card = self.hover_thread = self.snap_target = None
        self._z = 1
        self._anims.clear()
        self._anim_timer.stop()
        self.focus_cards, self.focus_threads = set(), set()
        self.focus_target = self.focus_t = self.focus_e = 0.0
        self.search_cards = None
        for v in self.views():                # фон закэширован во вьюхе, а режим фокуса его затемнял
            v.resetCachedContent()

    # --- анимации: один общий таймер, который спит, когда ничего не движется ---
    def animate(self, obj):
        self._anims.add(obj)
        if not self._anim_timer.isActive():
            self._anim_clock.restart()
            self._anim_timer.start()

    def _anim_tick(self):
        dt = min(self._anim_clock.restart() / 1000.0, 0.05)
        for obj in list(self._anims):
            if not obj.step(dt):
                self._anims.discard(obj)
                if obj in self._dying:
                    self._reap(obj)
        if not self._anims:
            self._anim_timer.stop()

    # --- режим фокуса: подсветить цепочку связанных карточек, остальное притушить ---
    def chain_of(self, card):
        seen, stack = {card}, [card]
        while stack:
            c = stack.pop()
            for t in c.threads:
                other = t.b if t.a is c else t.a
                if other not in seen:
                    seen.add(other)
                    stack.append(other)
            for cl in c.clips:                        # скреплённые карточки тоже одна цепочка
                other = cl.other if cl.owner is c else cl.owner
                if other not in seen:
                    seen.add(other)
                    stack.append(other)
        return seen, {t for c in seen for t in c.threads}

    def begin_focus(self, card):
        cards, threads = self.chain_of(card)
        if len(cards) < 2:                    # у одиночной карточки следить не за чем
            return False
        self.focus_cards, self.focus_threads = cards, threads
        self.focus_target = 1.0
        self.animate(self.fader)
        return True

    def end_focus(self):
        if self.search_cards is not None:     # поиск включён — возвращаемся к его подсветке
            self._apply_search()
            return
        self.focus_target = 0.0
        self.animate(self.fader)

    # --- поиск: подсвечиваем найденное тем же режимом фокуса, что и при удержании карточки ---
    def run_search(self, text, kinds):
        """Возвращает число найденных карточек или -1, если запрос пуст и фильтры выключены."""
        tokens = re.findall(r"\w+", _norm(text))
        if not tokens and not kinds:
            self.clear_search()
            return -1
        self.search_cards = {c for c in self.cards
                             if (not kinds or c.kind in kinds) and card_matches(c, tokens)}
        self._apply_search()
        return len(self.search_cards)

    def _apply_search(self):
        cards = self.search_cards
        self.focus_cards = set(cards)
        self.focus_threads = {t for t in self.threads if t.a in cards and t.b in cards}
        self.focus_target = 1.0
        self.animate(self.fader)

    def clear_search(self):
        if self.search_cards is None:
            return
        self.search_cards = None
        self.focus_target = 0.0
        self.animate(self.fader)

    def bump_z(self):
        self._z += 1
        return self._z

    def add_card(self, card, center, animate=False, delay=0.0):
        card.setPos(center - QPointF(card.w / 2, card.h / 2))
        z = self.bump_z()
        card.setZValue(z)
        card.shadow.setZValue(z - 0.5)
        self.addItem(card.shadow)
        self.addItem(card)
        self.cards.append(card)
        card._sync()
        if animate:
            card.start_drop(delay)
        self.mark_dirty()
        return card

    # --- ввод в досье и фото на досье ---
    def end_edit(self):
        c, self.editing = self.editing, None
        if c is not None:
            c.stop_edit()

    def _dossier_under(self, photo):
        """Досье со свободным фото-местом под центром снимка перетаскиваемого полароида."""
        if photo.dying or photo.falling:
            return None
        pt = photo.mapToScene(QPointF(12 + photo.pw / 2, 28 + photo.ph / 2))
        for c in sorted(self.cards, key=lambda c: c.zValue(), reverse=True):
            if (isinstance(c, DossierCard) and c.photo is None and c.incoming is None
                    and not c.dying and not c.falling and c.isVisible()
                    and c.slot_contains(c.mapFromScene(pt), SNAP_HOLD if c is photo.snap_to else SNAP_ENTER)):
                return c                                      # уже примагниченный отлипает не сразу (гистерезис)
        return None

    def photo_target(self, photo):
        d = self._dossier_under(photo)
        return d if (d is not None and not photo.clips and not photo.threads) else None

    def photo_drag_over(self, photo):
        tgt = self.photo_target(photo)
        photo.set_snap(tgt)                                   # полароид сужается в картинку и ныряет в слот (или обратно)
        if tgt is not self._slot_hot:
            if self._slot_hot is not None:
                self._slot_hot.set_slot_hot(False)
            self._slot_hot = tgt
            if tgt is not None:
                tgt.set_slot_hot(True)

    def photo_drag_end(self):
        hot, self._slot_hot = self._slot_hot, None
        if hot is not None:
            hot.set_slot_hot(False)

    def photo_drop(self, photo):
        self.photo_drag_end()
        d = photo.snap_to
        if d is not None and d.photo is None and d.incoming is None:
            photo.begin_attach(d)                             # доезжает в слот и становится фото досье
            return
        photo.set_snap(None)                                  # не над слотом: снова обычный полароид
        d = self._dossier_under(photo)
        if d is not None and (photo.clips or photo.threads):  # нитки и скрепки к фото не переносятся — не теряем их молча
            d.flash("Сними с фото нитки и скрепки")

    # --- нитки ---
    def begin_thread(self, card):
        self.set_hover_thread(None)
        self.preview = Thread(card, None, self.thread_color)
        self.addItem(self.preview)

    def update_preview(self, pos):
        prev = self.preview
        if prev is None:
            return
        zoom = self.views()[0].transform().m11() if self.views() else 1.0
        best, best_d = None, SNAP_RADIUS / zoom      # радиус магнита не зависит от зума
        for card in self.cards:
            if card is prev.a:
                continue
            pp = card.pin_pos()
            d = math.hypot(pp.x() - pos.x(), pp.y() - pos.y())
            if d <= best_d:
                best, best_d = card, d
        if best is not self.snap_target:
            if self.snap_target is not None:
                self.snap_target.set_pin_snap(False)
            if best is not None:
                best.set_pin_snap(True)
            self.snap_target = best
        prev.snapped = best is not None
        prev.free = best.pin_pos() if best is not None else pos
        prev.refresh()

    def finish_thread(self, pos):
        prev, self.preview = self.preview, None
        target, self.snap_target = self.snap_target, None
        if target is not None:
            target.set_pin_snap(False)
        if prev is None:
            return
        src = prev.a
        self.removeItem(prev)
        if target is None:                    # не примагнитилась — берём карточку под курсором
            for it in self.items(pos):
                if isinstance(it, Card) and it is not src and not it.dying:
                    target = it
                    break
        if target is not None:
            self.toggle_thread(src, target, prev.color_key, wobble=True)

    def set_thread_color(self, key):
        if key not in THREAD_COLORS:
            return
        self.thread_color = key
        if self.preview is not None:           # нитка в руке перекрашивается сразу
            self.preview.color_key = key
            self.preview.update()
        for c in self.cards:                    # свечение булавок подстраивается под цвет
            if c.pin_hot or c.pin_snap:
                c.update()

    def thread_at(self, pos):
        c = self.hover_card                   # булавка важнее нитки
        if c is not None:
            pp = c.pin_pos()
            if math.hypot(pos.x() - pp.x(), pos.y() - pp.y()) <= 16:
                return None
        for t in reversed(self.threads):
            if t.hit.contains(pos):
                return t
        return None

    def set_hover_thread(self, t):
        if t is self.hover_thread:
            return
        if self.hover_thread is not None:
            self.hover_thread.hover = False
            self.hover_thread.update()
        self.hover_thread = t
        if t is not None:
            t.hover = True
            t.update()

    def toggle_thread(self, a, b, color=None, label="", animate=False, delay=0.0, wobble=False,
                      length=None):
        """Соединяет карточки ниткой или, если нитка уже есть, убирает её."""
        for t in self.threads:
            if (t.a is a and t.b is b) or (t.a is b and t.b is a):
                self.remove_thread(t, True)
                return None
        t = Thread(a, b, color or self.thread_color, label, length)
        self.addItem(t)
        self.threads.append(t)
        a.threads.append(t)
        b.threads.append(t)
        a.moved.connect(t._on_moved)
        b.moved.connect(t._on_moved)
        self.mark_dirty()
        if animate:                           # нитка протягивается от булавки к булавке
            t.grow, t.delay = 0.0, delay
            t.refresh()
            self.animate(t)
        elif wobble:                          # соединили вручную: "щёлк" и дрожь
            t.start_wobble(1.3)
        return t

    def remove_thread(self, t, animate=False):
        animate = animate and t.grow > 0.0 and t not in self._dying
        for card in (t.a, t.b):
            if not animate:
                try:
                    card.moved.disconnect(t._on_moved)
                except (RuntimeError, TypeError):
                    pass
            if t in card.threads:
                card.threads.remove(t)
        if t in self.threads:
            self.threads.remove(t)
        if self.hover_thread is t:
            self.hover_thread = None
        self.focus_threads.discard(t)
        if animate:                                  # из логики убрали сразу, со сцены — когда втянется
            t.start_death()
            self._dying.add(t)
            self.animate(t)
        else:
            self._anims.discard(t)
            self._dying.discard(t)
            self.removeItem(t)
        self.mark_dirty()

    def remove_card(self, card, animate=False):
        animate = animate and card.isVisible() and not card.falling and not card.dying
        card.drop_fly_pin()                          # убрали на лету — ждущая булавка тоже не нужна
        card.release_group()
        card.carried = False
        for c in self.cards:
            if card in c._followers:
                c._followers.remove(card)
        for cl in list(card.clips):                  # скрепки без карточки не бывают
            self.remove_clip(cl, animate)
        for t in list(card.threads):
            self.remove_thread(t, animate)
        if self.editing is card:
            card.fresh = False                    # её и так убираем: stop_edit не должен убирать ещё раз
            self.end_edit()                       # (до остановки таймера: конец ввода может его разбудить)
        card.timer.stop()
        card._hold.stop()
        if self._slot_hot is card or (self._slot_hot is not None
                                      and getattr(card, "snap_to", None) is self._slot_hot):
            self._slot_hot.set_slot_hot(False)
            self._slot_hot = None
        self._anims.discard(card)
        self.focus_cards.discard(card)
        if self.search_cards is not None:
            self.search_cards.discard(card)
        if card.focusing:
            card.focusing = False
            self.end_focus()
        if card in self.cards:
            self.cards.remove(card)
        if self.hover_card is card:
            self.hover_card = None
        if animate:                                  # из логики убрали сразу, со сцены — когда улетит
            card.start_death()
            self._dying.add(card)
            self.animate(card)
        else:
            self._dying.discard(card)
            self.removeItem(card.shadow)
            self.removeItem(card)
        self.hints.set([], None)
        self.mark_dirty()

    def _reap(self, o):
        """Анимация удаления доиграла: убираем объект со сцены окончательно."""
        self._dying.discard(o)
        self._anims.discard(o)
        if isinstance(o, Card):
            for it in (o.shadow, o):
                if it.scene() is self:
                    self.removeItem(it)
        elif isinstance(o, Thread):
            for card in (o.a, o.b):
                try:
                    card.moved.disconnect(o._on_moved)
                except (RuntimeError, TypeError):
                    pass
            if o.scene() is self:
                self.removeItem(o)
        else:                                        # скрепка
            o.dead = True
            for it in (o.over, o.under):
                if it.scene() is self:
                    self.removeItem(it)

    # --- скрепки ---
    def clip_between(self, a, b):
        return any((c.owner is a and c.other is b) or (c.owner is b and c.other is a) for c in a.clips)

    def clip_group(self, card):
        """Карточка и все, кто прицеплен к ней скрепками (напрямую или через другие карточки)."""
        seen, stack = {card}, [card]
        while stack:
            c = stack.pop()
            for cl in c.clips:
                other = cl.other if cl.owner is c else cl.owner
                if other not in seen:
                    seen.add(other)
                    stack.append(other)
        return list(seen)

    def clip_slots_for(self, card):
        """Места для скрепок: по одному на каждую карточку, лежащую под карточкой под курсором."""
        slots = []
        if card.falling:
            return slots
        for other in self.cards:
            if other is card or other.falling or other.dragging or not other.isVisible():
                continue
            if other.zValue() > card.zValue():
                continue                                  # скрепку ставим на карточку под курсором, значит цепляем то, что под ней
            if self.clip_between(card, other):
                continue                                  # пара уже скреплена
            spot = best_clip_spot(card_poly(card), card_poly(other), card.uid + "|" + other.uid)
            if spot is not None:                          # по одной скрепке на каждую нижнюю карточку
                slots.append(ClipSlot(card, other, *spot))
        return slots

    def refresh_clip_hover(self, pos):
        """Показывает пунктирные силуэты над карточкой под курсором; возвращает тот, на который наведён курсор."""
        card = self.hover_card
        slots, hot = [], None
        if (card is not None and pos is not None and self.preview is None
                and not any(c.dragging or c.carried or c.threading for c in self.cards)):
            slots = self.clip_slots_for(card)
            best = 1e18
            for s in slots:
                if s.hit.contains(pos):
                    d = math.hypot(s.v.x() - pos.x(), s.v.y() - pos.y())
                    if d < best:
                        hot, best = s, d
        self.hints.set(slots, hot)
        return hot

    def clip_click(self, pos):
        """Клик по подсвеченному силуэту ставит скрепку. True — клик съеден."""
        card = self.hover_card
        if card is not None and card._near_pin(card.mapFromScene(pos)):
            return False                                  # булавка важнее
        hot = self.refresh_clip_hover(pos)
        if hot is None:
            return False
        self.add_clip_from_slot(hot)
        self.refresh_clip_hover(pos)
        return True

    def add_clip_from_slot(self, s):
        owner = s.top
        pl = owner.mapFromScene(s.v)                      # запоминаем место в координатах верхней карточки
        dl = owner.mapFromScene(s.v + s.d) - pl
        ang = math.degrees(math.atan2(dl.x(), -dl.y()))
        return self.add_clip(owner, s.bottom, pl, ang, s.kind, animate=True)

    def add_clip(self, owner, other, pos, ang, kind="cross", animate=False, delay=0.0):
        if owner is other or self.clip_between(owner, other):
            return None
        c = Clip(owner, other, pos, ang, kind)
        self.addItem(c.under)
        self.addItem(c.over)
        self.clips.append(c)
        owner.clips.append(c)
        other.clips.append(c)
        if animate:
            c.t, c.delay = 0.0, delay
        c.sync()
        if animate:
            self.animate(c)
        self.mark_dirty()
        return c

    def remove_clip(self, c, animate=False):
        if c.dead or c not in self.clips:
            return
        self.clips.remove(c)
        for card in (c.owner, c.other):
            if c in card.clips:
                card.clips.remove(c)
        animate = animate and c.delay <= 0 and c.owner.isVisible() and c.other.isVisible()
        if animate:                                  # из логики убрали сразу, со сцены — когда съедет
            c.start_death()
            self._dying.add(c)
            self.animate(c)
        else:
            c.dead = True
            self._anims.discard(c)
            self._dying.discard(c)
            for it in (c.over, c.under):
                if it.scene() is self:
                    self.removeItem(it)
        self.hints.set([], None)
        self.mark_dirty()

    def drawBackground(self, p, rect):
        p.save()
        # плитки без сглаживания: без кеша фона этот же код с включённой фильтрацией стоил 7-20 мс на весь экран
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform, False)
        p.setRenderHint(QPainter.RenderHint.Antialiasing, False)
        t = self.tile.width()
        x0 = int(math.floor(rect.left() / t)) * t
        y0 = int(math.floor(rect.top() / t)) * t
        p.drawTiledPixmap(QRectF(x0, y0, math.ceil((rect.right() - x0) / t) * t,
                                 math.ceil((rect.bottom() - y0) / t) * t), self.tile)
        p.restore()
        for fn in list(self.under):                    # дополнения: рисуют на пробке, под карточками и нитками
            p.save()
            try:
                fn(p, rect)
            except Exception:
                self.under.remove(fn)
                traceback.print_exc()
            finally:
                p.restore()
        if self.focus_e > 0.003:              # в режиме фокуса сама доска тоже темнеет
            p.fillRect(rect, QColor(0, 0, 0, int(95 * self.focus_e)))

def ease_out_back(t):
    c1 = 1.70158
    c3 = c1 + 1
    return 1 + c3 * (t - 1) ** 3 + c1 * (t - 1) ** 2


def draw_menu_icon(p, kind, c, s):
    if kind == "color":
        return
    p.save()
    p.translate(c)
    p.scale(s, s)
    if kind == "note":                           # жёлтый стикер с загнутым уголком
        p.setPen(QPen(QColor(0, 0, 0, 100), 1))
        p.setBrush(QColor("#f5e7a6"))
        p.drawRect(QRectF(-9, -9, 18, 18))
        p.setBrush(QColor("#d4bf66"))
        p.drawPolygon(QPolygonF([QPointF(9, 2), QPointF(9, 9), QPointF(2, 9)]))
    elif kind == "news":                         # газета: жирный заголовок и строчки
        p.setPen(QPen(QColor(0, 0, 0, 110), 1))
        p.setBrush(QColor("#ebe7d9"))
        p.drawRect(QRectF(-8, -10, 16, 20))
        p.setPen(QPen(QColor("#1c1a16"), 2.2))
        p.drawLine(QPointF(-5, -6), QPointF(5, -6))
        p.setPen(QPen(QColor("#555555"), 1.1))
        for y in (-1, 2, 5, 8):
            p.drawLine(QPointF(-5, y), QPointF(5, y))
    elif kind == "photo":                        # полароид
        p.setPen(QPen(QColor(0, 0, 0, 110), 1))
        p.setBrush(QColor("#f4f1ea"))
        p.drawRect(QRectF(-8, -10, 16, 20))
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#46566b"))
        p.drawRect(QRectF(-6, -8, 12, 11))
        p.setBrush(QColor("#2d3a4b"))
        p.drawPolygon(QPolygonF([QPointF(-6, 3), QPointF(-1, -3), QPointF(2, 0), QPointF(4, -2), QPointF(6, 3)]))
    elif kind == "page":                         # лист блокнота: рваный левый край, линейки и красное поле
        sheet = QPainterPath()
        sheet.moveTo(-6.0, -10.0)
        for x, y in ((-8.0, -6.5), (-5.5, -3.0), (-8.0, 0.5), (-5.8, 4.0), (-7.8, 7.0), (-6.0, 10.0)):
            sheet.lineTo(x, y)
        sheet.lineTo(9.0, 10.0)
        sheet.lineTo(9.0, -10.0)
        sheet.closeSubpath()
        p.setPen(QPen(QColor(0, 0, 0, 110), 1))
        p.setBrush(QColor("#f3efe0"))
        p.drawPath(sheet)
        p.setPen(QPen(QColor(120, 150, 185, 190), 1.0))
        for y in (-5.5, -1.5, 2.5, 6.5):
            p.drawLine(QPointF(-3.5, y), QPointF(7.0, y))
        p.setPen(QPen(QColor(200, 70, 60, 190), 1.0))
        p.drawLine(QPointF(-3.0, -9.0), QPointF(-3.0, 9.0))
    elif kind == "dossier":                      # досье: красная рамка, фото-квадрат и строчки
        p.setPen(QPen(QColor(0, 0, 0, 110), 1))
        p.setBrush(QColor("#f1e6b8"))
        p.drawRect(QRectF(-9, -10, 18, 20))
        p.setPen(QPen(QColor("#b32d24"), 0.9))
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawRect(QRectF(-7.4, -8.4, 14.8, 16.8))
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#8a7a52"))
        p.drawRect(QRectF(-6, -7, 6.5, 6.5))
        p.setBrush(QColor("#e9dca8"))
        p.drawEllipse(QPointF(-2.75, -5.3), 1.3, 1.3)
        p.drawPolygon(QPolygonF([QPointF(-5.4, -0.8), QPointF(-4.4, -3.3), QPointF(-1.1, -3.3), QPointF(-0.1, -0.8)]))
        p.setPen(QPen(QColor("#5a4a2a"), 1.0))
        for y in (-5.2, -2.6):
            p.drawLine(QPointF(1.6, y), QPointF(5.6, y))
        for y in (2.6, 5.4):
            p.drawLine(QPointF(-5.6, y), QPointF(5.6, y))
    elif kind == "search":                       # лупа
        p.setPen(QPen(QColor("white"), 2.2, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawEllipse(QPointF(-2.5, -2.5), 6.5, 6.5)
        p.drawLine(QPointF(2.5, 2.5), QPointF(9, 9))
    elif kind == "rename":                       # карандаш
        p.setPen(QPen(QColor("white"), 1.9, Qt.PenStyle.SolidLine,
                      Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawPolygon(QPolygonF([QPointF(-9, 9), QPointF(-7, 3), QPointF(5, -9), QPointF(9, -5), QPointF(-3, 7)]))
        p.drawLine(QPointF(2, -6), QPointF(6, -2))
    elif kind == "trash":
        p.setPen(QPen(QColor("white"), 1.9, Qt.PenStyle.SolidLine,
                      Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawLine(QPointF(-9, -6), QPointF(9, -6))                                  # крышка
        p.drawPolyline(QPolygonF([QPointF(-3, -6), QPointF(-3, -9), QPointF(3, -9), QPointF(3, -6)]))
        p.drawPolygon(QPolygonF([QPointF(-6.5, -3), QPointF(6.5, -3),
                                 QPointF(5, 9), QPointF(-5, 9)]))                    # бак
        p.drawLine(QPointF(-2, 0), QPointF(-2, 6))
        p.drawLine(QPointF(2, 0), QPointF(2, 6))
    p.restore()


def clamp01(x):
    return max(0.0, min(1.0, x))


def ease_in_out(t):
    return 4 * t * t * t if t < 0.5 else 1 - (-2 * t + 2) ** 3 / 2


def _draw_menu_object(p, kind, key):
    """Предмет меню с центром в (0, 0), размер примерно 40x40."""
    def box(x, y, w, h, color):
        p.fillRect(QRectF(x, y, w, h), QColor(color))

    def line(x1, y1, x2, y2, color, width):
        c = QColor(*color) if isinstance(color, tuple) else QColor(color)
        p.setPen(QPen(c, width, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawLine(QPointF(x1, y1), QPointF(x2, y2))

    def dot(x, y, r, color):
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(color))
        p.drawEllipse(QPointF(x, y), r, r)

    if kind == "color":                                   # катушка ниток
        box(-14, -19, 28, 7, "#c99a5b")
        box(-11, -12, 22, 24, MENU_SPOOL[key])
        for y in range(-12, 8, 5):
            line(-11, y, 11, y + 4, (0, 0, 0, 68), 1.2)
        box(-14, 12, 28, 7, "#a87a40")
    elif kind == "note":
        box(-17, -17, 34, 34, "#f5e28c")
        box(5, 5, 12, 12, "#d4bb55")
        for y in range(-9, 4, 6):
            line(-11, y, 11, y, "#5a4a20", 1.5)
    elif kind == "news":
        box(-15, -19, 30, 38, "#e8e4d4")
        box(-11, -14, 22, 6, "#1c1a16")
        for y in range(-3, 16, 4):
            line(-11, y, 11, y, "#666666", 1.2)
    elif kind == "dossier":                               # папка с ярлычком
        box(-19, -17, 17, 8, "#c9a056")
        box(-19, -12, 38, 28, "#dcb56d")
        box(-10, -4, 20, 9, "#f4ecc2")
    elif kind == "search":                                # латунная лупа
        line(5, 5, 17, 17, "#5a3b1c", 7)
        dot(-4, -4, 15, "#c7a14c")
        dot(-4, -4, 11, "#bfe0ee")
        line(-11, -6, -6, -11, "#ffffff", 3)
    elif kind == "rename":                                # карандаш
        p.save()
        p.rotate(45)
        box(-6, -20, 12, 7, "#d9868a")
        box(-6, -13, 12, 4, "#c3c9d0")
        box(-6, -9, 12, 20, "#e8b62c")
        line(0, -8, 0, 10, "#b98a16", 2)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#e3c393"))
        p.drawPolygon(QPolygonF([QPointF(-6, 11), QPointF(6, 11), QPointF(0, 21)]))
        p.setBrush(QColor("#2a2a2a"))
        p.drawPolygon(QPolygonF([QPointF(-2, 17.7), QPointF(2, 17.7), QPointF(0, 21)]))
        p.restore()
    elif kind == "photo":                                 # полароид
        box(-15, -18, 30, 36, "#fbf9f0")
        box(-11, -14, 22, 22, "#6f8796")
        dot(5, -8, 3.5, "#f3e7b0")
        line(-8, 3, -2, -4, "#3f5560", 4)
        line(-2, -4, 6, 3, "#3f5560", 4)
    elif kind == "page":                                  # лист блокнота
        box(-14, -18, 28, 36, "#f4f1e4")
        for y in range(-9, 14, 6):
            line(-11, y, 11, y, "#8fa6bd", 1.2)
        line(-8, -17, -8, 16, "#d9868a", 1.2)
    elif kind == "trash":                                 # мусорное ведро
        box(-12, -12, 24, 30, "#8d949d")
        box(-18, -17, 36, 5, "#c3c9d0")
        for x1, y1, x2, y2 in ((-6, -18, -6, -22), (-6, -22, 6, -22), (6, -22, 6, -18)):   # ручка крышки
            line(x1, y1, x2, y2, "#c3c9d0", 3)
        for x in (-7, 0, 7):
            line(x, -6, x, 12, "#454b53", 2)


_menu_sprites = {}


def _menu_sprite(kind, key, dpr):
    """Предмет меню с мягкой тенью (70x70 лог. px), рисуется один раз и кэшируется."""
    cache = (kind, key, dpr)
    pm = _menu_sprites.get(cache)
    if pm is not None:
        return pm
    res = max(2.0, dpr * 1.5)                             # с запасом: под курсором предмет растёт
    n = round(70 * res)

    def blank():
        img = QImage(n, n, QImage.Format.Format_ARGB32_Premultiplied)
        img.fill(Qt.GlobalColor.transparent)
        return img

    art = blank()
    q = QPainter(art)
    q.setRenderHint(QPainter.RenderHint.Antialiasing)
    q.translate(n / 2, n / 2)
    q.scale(res, res)
    _draw_menu_object(q, kind, key)
    q.end()
    sil = art.copy()
    q = QPainter(sil)
    q.setCompositionMode(QPainter.CompositionMode.CompositionMode_SourceIn)
    q.fillRect(sil.rect(), QColor(0, 0, 0, 135))
    q.end()
    small = max(1, round(n / (res * 2.5)))                # дешёвое размытие: уменьшить и растянуть обратно
    for size in (small, n):
        sil = sil.scaled(size, size, Qt.AspectRatioMode.IgnoreAspectRatio,
                         Qt.TransformationMode.SmoothTransformation)
    out = blank()
    q = QPainter(out)
    q.drawImage(QPointF(2.3 * res, 3.5 * res), sil)
    q.drawImage(QPointF(0, 0), art)
    q.end()
    pm = _menu_sprites[cache] = QPixmap.fromImage(out)
    return pm


class MenuItem:
    def __init__(self, kind, key, angle, label):
        self.kind, self.key, self.label = kind, key, label
        self.angle = angle              # направление от центра (0 = вправо, 90 = вниз)
        self.hot = 0.0                  # 0..1 — плавный отклик на наведение


class RadialMenu:
    """Предметы на столе следователя, вылетающие из-под курсора при зажатом колёсике.
    Выбор — движением в сторону предмета. Рисуется поверх вьюпорта в экранных координатах."""

    def __init__(self, origin, scene_pos, items, target, current, bounds, in_hand=False):
        self.origin = QPointF(origin)     # точка нажатия: от неё считаем направление
        self.center = QPointF(max(bounds.left() + MENU_EDGE, min(bounds.right() - MENU_EDGE, origin.x())),
                              max(bounds.top() + MENU_EDGE, min(bounds.bottom() - MENU_EDGE, origin.y())))
        self.scene_pos = scene_pos
        self.items = items
        self.target = target              # карточка или нитка под курсором (для корзины)
        self.current = current            # выбранный цвет нитки
        self.in_hand = in_hand            # уже тянут настоящую нитку
        self.cursor = QPointF(origin)
        self.tip = QPointF(self.center)   # свободный конец нитки меню
        self.age = 0.0
        self.q = 0.0                      # 0..1 — прогресс закрытия
        self.opening = True
        self.hover = None
        self.pin_zoom = 1.0               # масштаб доски: булавка из центра переходит на неё

    def advance(self, dt):
        if self.opening:
            self.age += dt
        else:
            self.q += dt / MENU_CLOSE
        sm = 1.0 - math.exp(-dt / 0.045)
        for it in self.items:
            it.hot += ((1.0 if it is self.hover else 0.0) - it.hot) * sm
        goal = self.item_pos(self.hover) if self.hover is not None else self.cursor
        self.tip += (goal - self.tip) * sm
        return self.q < 1.0

    def item_pos(self, it, dist=MENU_DIST):
        a = math.radians(it.angle)
        return self.center + QPointF(math.cos(a), math.sin(a)) * dist

    def item_at(self, pos):
        dx, dy = pos.x() - self.origin.x(), pos.y() - self.origin.y()
        if math.hypot(dx, dy) <= MENU_DEAD:
            return None
        # с ниткой в руке курсор уезжает далеко тянуть её — там цвета не переключаем
        if self.in_hand and math.hypot(pos.x() - self.center.x(), pos.y() - self.center.y()) > MENU_DIST + 45:
            return None
        a = math.degrees(math.atan2(dy, dx))
        found, best = None, MENU_SPREAD
        for it in self.items:
            d = abs((a - it.angle + 540) % 360 - 180)
            if d < best:
                found, best = it, d
        return found

    def paint(self, p, bounds):
        if self.q >= 1.0:
            return
        cl = ease_in_out(clamp01(self.q))
        c = self.center
        dpr = p.device().devicePixelRatioF()
        p.save()
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)

        p.setOpacity(clamp01(self.age / 0.18) * (1.0 - cl))          # доска вокруг темнеет
        dim = QRadialGradient(c, 150)
        dim.setColorAt(0.0, QColor(0, 0, 0, 170))
        dim.setColorAt(20 / 150, QColor(0, 0, 0, 170))
        dim.setColorAt(1.0, QColor(0, 0, 0, 0))
        p.fillRect(bounds, dim)

        p.setOpacity(1.0 - cl)
        if not self.in_hand:                                         # нитка от булавки за курсором
            hover_color = self.hover.key if self.hover is not None and self.hover.kind == "color" else self.current
            tip = self.tip + (c - self.tip) * cl
            path = QPainterPath(c)
            path.quadTo((c + tip) / 2 + QPointF(0, 20), tip)
            p.setPen(QPen(QColor(MENU_SPOOL[hover_color]), 3.5, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawPath(path)

        for it in self.items:
            chosen = it is self.hover
            if not self.opening and chosen and it.kind in ("note", "news", "dossier", "search"):
                continue                                             # отсюда уже летит настоящая карточка
            delay = ((it.angle + 580) % 360) * 0.0007                # вылетают волной по кругу
            u = clamp01((self.age - delay) / MENU_OPEN)
            grow = 1 + 2.2 * (u - 1) ** 3 + 1.2 * (u - 1) ** 2       # с небольшим перелётом
            pos = self.item_pos(it, MENU_DIST * grow * (1.0 if chosen else 1.0 - cl))
            pulse = 1.0 + math.sin(cl * math.pi) * 0.25 if chosen else 1.0 - cl
            scale = grow * (1.0 + it.hot * 0.4) * pulse
            if scale <= 0.01:
                continue
            p.setOpacity(1.0 - cl ** 3 if chosen else 1.0 - cl)
            p.save()
            p.translate(pos - QPointF(0, it.hot * 6))
            p.rotate(math.degrees(math.sin(it.angle) * 0.12 * (1.0 - it.hot)))   # лежат чуть криво
            p.scale(scale, scale)
            sprite = _menu_sprite(it.kind, it.key if it.kind == "color" else "", dpr)
            p.drawPixmap(QRectF(-35, -35, 70, 70), sprite, QRectF(sprite.rect()))
            p.restore()
            if it.kind == "color" and it.key == self.current:        # точка под текущей катушкой
                p.setPen(Qt.PenStyle.NoPen)
                p.setBrush(QColor("white"))
                r = 3.5 * clamp01(grow)
                p.drawEllipse(pos + QPointF(0, 28), r, r)

        # булавка: если выбрали карточку — не гаснет, а остаётся её прикалывать
        stays = not self.opening and self.hover is not None and self.hover.kind in ("note", "news", "dossier")
        p.setOpacity(1.0 if stays else 1.0 - cl)
        p.translate(c)
        if stays:
            z = 1.0 + (self.pin_zoom - 1.0) * cl
            p.scale(z, z)
        draw_held_pin(p, 1.0)
        p.restore()


def menu_icon(kind, size=36):
    pm = QPixmap(size, size)
    pm.fill(Qt.GlobalColor.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    draw_menu_icon(p, kind, QPointF(size / 2, size / 2), size / 24)
    p.end()
    return QIcon(pm)


class FilterButton(QAbstractButton):
    """Фильтр поиска: тот же предмет, что в меню. Выбранный приподнят и обведён красным карандашом."""

    def __init__(self, kind, parent):
        super().__init__(parent)
        self.kind = kind
        self.setCheckable(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        c = QPointF(self.width() / 2, self.height() / 2)
        lift = 4 if self.isChecked() else (2 if self.underMouse() else 0)
        sprite = _menu_sprite(self.kind, "", self.devicePixelRatioF())
        p.drawPixmap(QRectF(c.x() - 30, c.y() - 30 - lift, 60, 60), sprite, QRectF(sprite.rect()))
        if self.isChecked():
            p.setPen(QPen(QColor("#c62828"), 2.2, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            p.drawArc(QRectF(c.x() - 25, c.y() - 27, 50, 52), 40 * 16, 345 * 16)     # от руки: чуть не сходится
            p.drawArc(QRectF(c.x() - 23, c.y() - 26, 48, 50), 20 * 16, 60 * 16)


class CrossButton(QAbstractButton):
    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setPen(QPen(QColor("#b9262c" if self.underMouse() else "#6a5a3a"), 2.4, Qt.PenStyle.SolidLine,
                      Qt.PenCapStyle.RoundCap))
        p.drawLine(QPointF(7, 7), QPointF(17, 18))
        p.drawLine(QPointF(17, 6), QPointF(7, 17))


class SearchPanel(QFrame):
    """Бланк поиска «в руке»: запрос по линейке, предметы-фильтры, красный штамп. Вокруг — поле под тень."""
    changed = Signal()
    PW, PH, M = 400, 132, 32                                   # размер листа и поля под тень

    def __init__(self, parent):
        super().__init__(parent)
        m = self.M
        self.setFixedSize(self.PW + 2 * m, self.PH + 2 * m)
        self.paper = QRect(m, m, self.PW, self.PH)
        self._back = None                                      # лист с тенью печётся один раз
        self.stamp = ""
        self.edit = PlainPasteEdit()
        self.edit.setParent(self)
        self.edit.setFont(hand_font(14))
        self.edit.setPlaceholderText("Кого ищем?")
        self.edit.setStyleSheet("QLineEdit { background: transparent; border: none; color: #2b2418;"
                                " selection-background-color: #c9a056; }")
        self.edit.setGeometry(m + 18, m + 14, self.PW - 62, 34)
        self.edit.textChanged.connect(lambda _t: self.changed.emit())
        self.close_btn = CrossButton(self)
        self.close_btn.setGeometry(m + self.PW - 32, m + 8, 24, 24)
        self.close_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.buttons = {}
        for i, (kind, tip) in enumerate((("note", "Записки"), ("news", "Газеты"), ("photo", "Фотки"),
                                         ("dossier", "Досье"), ("page", "Листы блокнота"))):
            b = FilterButton(kind, self)
            b.setToolTip(tip)
            b.setGeometry(m + 10 + i * 54, m + 62, 56, 62)
            b.toggled.connect(lambda _c: self.changed.emit())
            self.buttons[kind] = b

    def kinds(self):
        return {k for k, b in self.buttons.items() if b.isChecked()}

    def set_info(self, n):
        self.stamp = "" if n < 0 else ("пусто" if n == 0 else f"найдено {n}")
        self.update()

    def reset(self):
        for w in [self.edit, *self.buttons.values()]:
            w.blockSignals(True)
        self.edit.clear()
        for b in self.buttons.values():
            b.setChecked(False)
        for w in [self.edit, *self.buttons.values()]:
            w.blockSignals(False)
        self.set_info(-1)

    def mousePressEvent(self, e):
        e.setAccepted(self.paper.contains(e.position().toPoint()))     # поля с тенью щелчки пропускают на доску

    def _bake(self, ratio):
        pm = QPixmap(round(self.width() * ratio), round(self.height() * ratio))
        pm.setDevicePixelRatio(ratio)
        pm.fill(Qt.GlobalColor.transparent)
        q = QPainter(pm)
        q.setRenderHint(QPainter.RenderHint.Antialiasing)
        q.setPen(Qt.PenStyle.NoPen)
        r = QRectF(self.paper)
        q.setBrush(QColor(0, 0, 0, 9))
        for g in range(20, 0, -2):                             # большая мягкая тень: лист висит над доской
            q.drawRoundedRect(r.translated(0, 10).adjusted(-g, -g, g, g), g + 2, g + 2)
        q.fillRect(r, QColor("#efe4c0"))
        q.setPen(QPen(QColor("#8a7a55"), 1))
        q.drawLine(QPointF(r.left() + 18, r.top() + 50), QPointF(r.right() - 18, r.top() + 50))
        q.end()
        return pm

    def paintEvent(self, e):
        ratio = self.devicePixelRatioF()
        if self._back is None or self._back.devicePixelRatio() != ratio:
            self._back = self._bake(ratio)
        p = QPainter(self)
        p.drawPixmap(0, 0, self._back)
        if self.stamp:
            p.setRenderHint(QPainter.RenderHint.Antialiasing)
            p.translate(self.paper.right() - 62, self.paper.top() + 96)
            p.rotate(-8)
            p.setPen(QPen(QColor("#b9262c"), 2))
            p.setFont(hand_font(11))
            box = QRectF(-52, -14, 104, 28)
            p.drawRoundedRect(box, 3, 3)
            p.drawText(box, Qt.AlignmentFlag.AlignCenter, self.stamp)

    def snapshot(self):
        """Картинка бланка со всем содержимым — она и летает, пока настоящий виджет спрятан."""
        ratio = self.devicePixelRatioF()
        pm = QPixmap(round(self.width() * ratio), round(self.height() * ratio))
        pm.setDevicePixelRatio(ratio)
        pm.fill(Qt.GlobalColor.transparent)
        self.render(pm, QPoint(), QRegion(), QWidget.RenderFlag.DrawChildren)
        return pm


def smooth01(x):
    x = max(0.0, min(1.0, x))
    return x * x * (3.0 - 2.0 * x)


class DrawerFolder:
    """Папка в шкафу. name=None — «папка с плюсом» (новая доска)."""

    def __init__(self, name):
        self.name = name
        self.hover = 0.0      # 0..1: папка приподнята, справа выезжает табличка
        self.pick = 0.0       # 0..1: выбранную папку вытащили вверх
        self.slide = 0.0      # 1..0: папка ещё съезжает на место удалённой
        self.tab = None       # место язычка; закрепляется, чтобы не прыгал при сдвиге стопки


class Drawer:
    """Металлический выдвижной шкаф с досками в левом верхнем углу окна. Рисуется поверх вьюпорта
    в экранных координатах (как радиальное меню), от зума и сдвига доски не зависит.
    ext — y верхней кромки передней панели: чем больше, тем дальше выдвинут ящик.
    Ручка торчит на верхней грани окна. Щелчок «пинает» ящик на KICK (видна папка с плюсом),
    протягивание за ручку выдвигает его целиком (видны папки сохранённых досок)."""

    X0, FH, PEEK = 24, 64, 22            # левый отступ, высота передней панели, сколько её видно в закрытом виде
    KICK = 118                           # на сколько ящик выдвигается от щелчка
    STEP, FW, FHT, GAP, PW = 38, 150, 92, 14, 190    # шаг папок (виден только корешок), размеры папки, зазор до панели, макс. ширина таблички
    TEAR_LIFT, TEAR_RIP, TEAR_RISE = 0.3, 0.6, 72.0   # удаление: подъём (с), разрыв (с), высота подъёма
    RIM, WALL = 6, 11                    # борт ящика: закатанная кромка и внутренняя стенка (пока видна лишь у самой кромки)

    def __init__(self, view):
        self.view = view
        self.ext = self.closed()
        self.vel, self.target = 0.0, self.ext
        self.k, self.c = 200.0, 28.0         # пружина: жёсткость и вязкость
        self.drag = None                     # [y нажатия, ext в момент нажатия, ушли ли дальше щелчка]
        self.folders = [DrawerFolder(None)]
        self.scroll = self.scroll_t = 0.0
        self.hot = None                      # индекс папки под курсором
        self.hot_panel = False               # курсор на передней панели (ручке)
        self.hot_btn = None                  # курсор на карточке «Сохранить» / «Сохранить как»
        self.btn_down = None                 # нажата эта карточка (ждём отпускания)
        self.btn_over = False                # и курсор всё ещё над ней
        self.flash = None                    # [какая карточка, сколько ещё показывать штамп «сохранено»]
        self.busy = False                    # папка выбрана: шкаф доигрывает анимацию, доска не трогается
        self.closing = False
        self.pick_i = None
        self.torn = None                     # удаляемая папка, пока играет анимация
        self.renaming = None                 # (папка, текст, каретка, выделено, занято), пока печатают имя
        self.after = None                    # что сделать, когда шкаф закроется (загрузить доску / создать новую)
        self._ready = None
        self._last_bottom = 0
        self.font = QFont()
        self.font.setPointSize(10)
        self.font.setBold(True)
        self.clock = QElapsedTimer()
        self._vt = QElapsedTimer()
        self.timer = QTimer(view)
        self.timer.setTimerType(Qt.TimerType.PreciseTimer)
        self.timer.setInterval(16)
        self.timer.timeout.connect(self._tick)

    # --- геометрия ---
    def closed(self):
        return -float(self.FH - self.PEEK)

    def full(self):
        return max(self.KICK + 90.0, min(self.view.viewport().height() * 0.78, 470.0))

    def width(self):
        return max(168, min(214, self.view.viewport().width() - 2 * self.X0))

    def fwid(self):                          # папка не должна залезать на стенки, даже если ящик ужали окном
        return max(110, min(self.FW, self.width() - 2 * (self.RIM + self.WALL) - 12))

    def panel(self):
        return QRectF(self.X0 - 4, self.ext, self.width() + 8, self.FH)

    def tray(self):
        return QRectF(self.X0, 0.0, self.width(), max(0.0, self.ext))

    def shown(self):
        return self.ext > self.closed() + 1.0

    def holder(self):
        """Латунная рамка-держатель для карточек на передней панели."""
        pr = self.panel()
        return QRectF(pr.left() + 16, pr.top() + 9, pr.width() - 32, 28)

    def btn_rects(self):
        h = self.holder()
        cw = (h.width() - 9.0) / 2.0
        return {"save": QRectF(h.left() + 3.0, h.top() + 3.0, cw, h.height() - 6.0),
                "save_as": QRectF(h.left() + 6.0 + cw, h.top() + 3.0, cw, h.height() - 6.0)}

    def btn_at(self, pos):
        if self.busy or not self.shown():
            return None
        for k, r in self.btn_rects().items():
            if r.top() >= 0.0 and r.contains(pos):
                return k
        return None

    def captures(self, pos):
        return (self.drag is not None or self.btn_down is not None or self.panel().contains(pos)
                or (self.ext > 0.0 and self.tray().contains(pos)))

    def fx(self):                            # папки стоят по центру ящика
        return self.X0 + (self.width() - self.fwid()) / 2

    def folder_top(self, i):
        return self.ext - self.GAP - self.FHT - i * self.STEP + (self.scroll if i else 0.0)

    def alpha(self):
        """Папки сохранённых досок проявляются, когда ящик выдвинут почти целиком."""
        return smooth01(((self.ext - self.KICK) / max(1.0, self.full() - self.KICK) - 0.1) / 0.5)

    def scroll_max(self):
        n = len(self.folders) - 1
        return max(0.0, n * self.STEP + self.GAP + self.FHT + 8 - self.full())

    def folder_at(self, pos):
        if not self.tray().contains(pos) or not (self.fx() <= pos.x() <= self.fx() + self.fwid()):
            return None
        for i in range(len(self.folders)):
            if i and self.alpha() < 0.6:
                break
            top = self.folder_top(i)
            if top <= pos.y() < top + (self.FHT if i == 0 else self.STEP):
                return i
        return None

    # --- управление ---
    def _load_if_closed(self):
        if not self.shown():                 # открываем с нуля — перечитываем список досок
            old = {f.name: f for f in self.folders}
            self.folders = [self.folders[0]] + [old.get(n) or DrawerFolder(n) for n in list_boards()]
            self.scroll = self.scroll_t = 0.0

    def wake(self):
        if not self.timer.isActive():
            self.clock.restart()
            self.timer.start()

    def go(self, target, k, c, vel=None):
        self.target, self.k, self.c = target, k, c
        if vel is not None:
            self.vel = vel
        self.wake()

    def kick(self):
        self._load_if_closed()
        self.go(float(self.KICK), 240.0, 17.0, 450.0)       # пнули: рывок и пара затухающих отскоков

    def open_full(self):
        self._load_if_closed()
        self.go(self.full(), 170.0, 24.0)

    def close(self):
        if self.busy or (not self.shown() and self.target <= self.closed() + 1.0):
            return
        self.go(self.closed(), 210.0, 29.0)

    def on_resize(self):
        full = self.full()
        if self.shown() and (self.ext > full or self.target > full):
            self.go(min(self.target, full), self.k, self.c)

    def press(self, pos):
        if self.busy:
            return
        b = self.btn_at(pos)
        if b is not None:                                    # карточка в держателе: нажатие, действие — при отпускании
            self.btn_down, self.btn_over = b, True
            self._dirty()
            return
        if self.panel().contains(pos):
            self.drag = [pos.y(), self.ext, False]
            self.vel = 0.0
            self._vt.start()
            return
        i = self.folder_at(pos)
        if i is not None:
            self.choose(i)

    def drag_to(self, pos):
        d = self.drag
        if d is None:
            return
        if not d[2] and abs(pos.y() - d[0]) > 4:
            d[2] = True
            self._load_if_closed()
        if not d[2]:
            return
        new = max(self.closed(), min(self.full(), d[1] + pos.y() - d[0]))
        dt = max(0.004, self._vt.restart() / 1000.0)
        self.vel = 0.6 * self.vel + 0.4 * (new - self.ext) / dt
        self.ext = self.target = new
        self._dirty()

    def release(self, pos):
        d, self.drag = self.drag, None
        if d is None:
            return
        if not d[2]:                                         # просто щёлкнули по ручке
            if self.shown():
                self.close()
            else:
                self.kick()
            return
        proj = self.ext + self.vel * 0.12                    # куда ящик докатится с такой скоростью
        full = self.full()
        if proj > (self.KICK + full) / 2:
            self.open_full()
        elif proj > self.KICK * 0.5:
            self.go(float(self.KICK), 200.0, 26.0)
        else:
            self.go(self.closed(), 210.0, 29.0)

    def btn_track(self, pos):
        over = self.btn_at(pos) == self.btn_down
        if over != self.btn_over:
            self.btn_over = over
            self._dirty()

    def release_btn(self, pos):
        k, self.btn_down = self.btn_down, None
        over = k is not None and self.btn_at(pos) == k
        self._dirty()
        if over:
            QTimer.singleShot(0, lambda: self._do_save(k))   # диалог сохранения — уже вне обработчика мыши

    def _do_save(self, key):
        if self.busy:
            return
        ok = self.view.save_board(save_as=(key == "save_as"))
        if ok:
            self.reload_folders()                            # новая доска сразу появляется в ящике
            self.flash = [key, 1.3]
            self.wake()

    def reload_folders(self):
        old = {f.name: f for f in self.folders}
        self.folders = [self.folders[0]] + [old.get(n) or DrawerFolder(n) for n in list_boards()]
        self.scroll_t = max(0.0, min(self.scroll_t, self.scroll_max()))
        self.scroll = min(self.scroll, self.scroll_max())

    def hover_at(self, pos):
        hot, panel, btn = None, False, None
        if pos is not None and not self.busy and self.drag is None and self.btn_down is None:
            btn = self.btn_at(pos)
            if btn is None:
                if self.panel().contains(pos):
                    panel = True
                else:
                    hot = self.folder_at(pos)
        if hot != self.hot or panel != self.hot_panel or btn != self.hot_btn:
            self.hot, self.hot_panel, self.hot_btn = hot, panel, btn
            self.wake()

    def wheel(self, pos, dy):
        if self.shown() and self.alpha() > 0.5 and self.tray().contains(pos):
            self.scroll_t = max(0.0, min(self.scroll_max(), self.scroll_t + dy / 120.0 * self.STEP * 1.5))
            self.wake()

    def choose(self, i):
        action = self.view.drawer_choose(self.folders[i].name)   # None — пользователь отказался
        if action is None:
            return
        self.busy, self.closing = True, False
        self.pick_i, self.after = i, action
        self.hot = None
        self.wake()

    # --- удаление папки ---
    def tear(self, name):
        """Папка поднимается, рвётся пополам и исчезает, задние сдвигаются на её место."""
        i = next((n for n, f in enumerate(self.folders) if n and f.name == name), None)
        if i is None or not self.shown():
            self.reload_folders()
            return
        for n, f in enumerate(self.folders):
            if f.tab is None:
                f.tab = n % 3
        f = self.folders[i]
        y = self.folder_top(i) - 9.0 * f.hover
        f.hover = 0.0
        mid = self.fwid() / 2.0
        seam = [mid + (0.0 if k in (0, 9) else random.uniform(-7.0, 7.0)) for k in range(10)]   # рваный край
        self.torn = {"f": f, "i": i, "t": 0.0, "y": y, "rise": max(0.0, min(self.TEAR_RISE, y - 6.0)),
                     "seam": seam, "removed": False}
        self.hot = None
        self.busy = True
        self.wake()

    def _advance_tear(self, dt):
        active = False
        for f in self.folders:
            if f.slide > 0.0:
                f.slide = max(0.0, f.slide - dt / 0.34)
                active = True
        d = self.torn
        if d is None:
            return active
        d["t"] += dt
        if not d["removed"] and d["t"] >= self.TEAR_LIFT + self.TEAR_RIP * 0.7:
            d["removed"] = True                              # половинки ещё тают, а стопка уже смыкается
            k = self.folders.index(d["f"])
            del self.folders[k]
            for f in self.folders[k:]:
                f.slide = 1.0
            self.scroll_t = max(0.0, min(self.scroll_t, self.scroll_max()))
        if d["t"] >= self.TEAR_LIFT + self.TEAR_RIP:
            self.torn = None
            self.busy = False
        return True

    def _paint_torn(self, p):
        d = self.torn
        if d is None or d["t"] < self.TEAR_LIFT:
            return
        u = min(1.0, (d["t"] - self.TEAR_LIFT) / self.TEAR_RIP)
        opened = smooth01(u / 0.55)                          # сначала надрыв сверху вниз
        gone = smooth01((u - 0.4) / 0.6)                     # потом половинки разлетаются и тают
        pad, w, h = 8.0, float(self.fwid()), float(self.FHT)
        sheet = d.get("sheet")
        if sheet is None:
            ratio = self.view.viewport().devicePixelRatioF()
            sheet = d["sheet"] = QPixmap(int((w + 2 * pad) * ratio), int((h + 2 * pad) * ratio))
            sheet.setDevicePixelRatio(ratio)
            sheet.fill(Qt.GlobalColor.transparent)
            q = QPainter(sheet)
            q.setRenderHint(QPainter.RenderHint.Antialiasing)
            self._paint_folder(q, pad, pad, d["f"], d["i"], shadow=False)
            q.end()
        x, y = self.fx(), d["y"] - d["rise"]
        seam = [QPointF(sx, h * k / 9.0) for k, sx in enumerate(d["seam"])]
        for side in (-1.0, 1.0):
            edge = -pad if side < 0 else w + pad
            top, bottom = QPointF(seam[0].x(), -pad), QPointF(seam[-1].x(), h + pad)
            half = QPainterPath()
            half.addPolygon(QPolygonF([QPointF(edge, -pad), top, *seam, bottom, QPointF(edge, h + pad)]))
            half.closeSubpath()
            p.save()
            p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
            p.setOpacity(1.0 - gone)
            p.translate(x + w / 2.0 + side * 24.0 * gone, y + h + 28.0 * gone * gone)
            p.rotate(side * (11.0 * opened + 9.0 * gone))
            p.translate(-w / 2.0, -h)
            p.setClipPath(half, Qt.ClipOperation.IntersectClip)
            p.drawPixmap(QPointF(-pad, -pad), sheet)
            p.setPen(QPen(QColor(250, 240, 212, int(220 * opened)), 2.4))      # светлые волокна на разрыве
            p.drawPolyline(QPolygonF(seam[1:]))
            p.restore()

    # --- анимация ---
    def advance(self, dt):
        active = False
        full = self.full()
        if self.target > full:
            self.target = full
        if self.drag is None:
            h = dt / 4.0
            for _ in range(4):
                self.vel += (self.k * (self.target - self.ext) - self.c * self.vel) * h
                self.ext += self.vel * h
            if self.ext < self.closed():
                self.ext, self.vel = self.closed(), 0.0
            if abs(self.target - self.ext) < 0.4 and abs(self.vel) < 6.0:
                self.ext, self.vel = self.target, 0.0
            else:
                active = True
        if self.flash is not None:
            self.flash[1] -= dt
            if self.flash[1] <= 0.0:
                self.flash = None
            active = True
        if abs(self.scroll_t - self.scroll) > 0.3:
            self.scroll += (self.scroll_t - self.scroll) * min(1.0, dt * 14.0)
            active = True
        else:
            self.scroll = self.scroll_t
        if self._advance_tear(dt):
            active = True
        for i, f in enumerate(self.folders):
            want = 1.0 if i == self.hot else 0.0
            if f.hover != want:
                f.hover += (want - f.hover) * min(1.0, dt * 12.0)
                if abs(want - f.hover) < 0.004:
                    f.hover = want
                else:
                    active = True
        if self.busy and self.pick_i is not None:
            f = self.folders[self.pick_i]
            if f.pick < 1.0:
                f.pick = min(1.0, f.pick + dt / 0.24)        # папка выезжает вверх...
                active = True
            if f.pick >= 0.7 and not self.closing:
                self.closing = True                          # ...и, не дожидаясь конца, шкаф начинает закрываться
                self.go(self.closed(), 210.0, 29.0)
            if self.closing:
                active = True
                if self.ext <= self.closed():                # закрылся — выполняем выбранное действие
                    f.pick = 0.0
                    self._ready, self.after = self.after, None
                    self.closing = False                         # busy снимет само действие, когда закончит
                    self.pick_i = None
                    active = False
        return active

    def _dirty(self):
        bottom = int(max(self._last_bottom, self.ext + self.FH)) + 40
        self._last_bottom = int(self.ext + self.FH)
        self.view.viewport().update(QRect(0, 0, self.X0 + self.width() + self.PW + 60, bottom))   # табличка выезжает за борт

    def _tick(self):
        dt = min(0.05, self.clock.restart() / 1000.0)
        active = self.advance(dt)
        self._dirty()
        if not active:
            self.timer.stop()
        action, self._ready = self._ready, None
        if action is not None:
            try:
                action()
            except Exception:
                self.busy = False
                raise

    # --- отрисовка ---
    def paint(self, p, r):
        ext, w, x0 = self.ext, self.width(), self.X0
        p.save()
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setPen(Qt.PenStyle.NoPen)
        for i in range(6):                                   # мягкая тень ящика на доске
            g = i * 2.5
            p.setBrush(QColor(0, 0, 0, 15 - i * 2))
            p.drawRoundedRect(QRectF(x0 + 2 - g, -30.0, w + 8 + 2 * g, ext + self.FH + 39 + g), 8, 8)
        if ext > 0.0:
            self._paint_tray(p)
            self._paint_plates(p)
            self._paint_torn(p)
        self._paint_panel(p)
        p.restore()

    def _wall_w(self, y):
        """Ширина видимой внутренней стенки на высоте y: к зрителю (вниз) стенка шире — перспектива."""
        return self.WALL * (0.5 + 0.5 * min(1.0, max(0.0, y) / 470.0))

    def _paint_tray(self, p):
        ext, w, x0 = self.ext, self.width(), self.X0
        rim, wall = self.RIM, self.WALL
        tray = QRectF(x0, 0.0, w, ext)
        p.save()
        p.setClipRect(tray, Qt.ClipOperation.IntersectClip)
        g = QLinearGradient(0.0, 0.0, 0.0, ext)              # дно: у задней стенки темно, к передней светлее
        g.setColorAt(0.0, QColor(8, 9, 11))
        g.setColorAt(0.55, QColor(30, 33, 38))
        g.setColorAt(1.0, QColor(58, 62, 69))
        p.fillRect(tray, g)
        p.setPen(QPen(QColor(255, 255, 255, 9), 1.0))        # рифление штампованного дна
        for yy in range(6, int(ext), 9):
            p.drawLine(QPointF(x0 + rim + wall, yy), QPointF(x0 + w - rim - wall, yy))
        p.setPen(Qt.PenStyle.NoPen)
        lx, rx = x0 + rim, x0 + w - rim                      # внутренние стенки: трапеции, к зрителю шире
        for left in (True, False):
            e0, e1 = self._wall_w(0.0), self._wall_w(ext)
            if left:
                poly = QPolygonF([QPointF(lx, 0.0), QPointF(lx + e0, 0.0), QPointF(lx + e1, ext), QPointF(lx, ext)])
                wg = QLinearGradient(lx, 0.0, lx + wall, 0.0)         # свет слева-сверху: левая стенка в тени
                wg.setColorAt(0.0, QColor(78, 84, 92))
                wg.setColorAt(1.0, QColor(30, 33, 38))
                ao = QLinearGradient(lx + wall, 0.0, lx + wall + 9.0, 0.0)
            else:
                poly = QPolygonF([QPointF(rx, 0.0), QPointF(rx - e0, 0.0), QPointF(rx - e1, ext), QPointF(rx, ext)])
                wg = QLinearGradient(rx, 0.0, rx - wall, 0.0)         # правая стенка освещена
                wg.setColorAt(0.0, QColor(150, 158, 167))
                wg.setColorAt(1.0, QColor(62, 67, 74))
                ao = QLinearGradient(rx - wall, 0.0, rx - wall - 9.0, 0.0)
            ao.setColorAt(0.0, QColor(0, 0, 0, 110))         # тёмный угол там, где дно упирается в стенку
            ao.setColorAt(1.0, QColor(0, 0, 0, 0))
            p.setBrush(wg)
            p.drawPolygon(poly)
            fx0 = lx + wall if left else rx - wall - 9.0
            p.fillRect(QRectF(fx0, 0.0, 9.0, ext), ao)
        for left in (True, False):                           # закатанные кромки бортов
            wx = x0 if left else x0 + w - rim
            rg = QLinearGradient(wx, 0.0, wx + rim, 0.0)
            if left:
                stops = ((0.0, (92, 98, 106)), (0.35, (236, 240, 244)), (0.7, (168, 175, 183)), (1.0, (104, 110, 118)))
            else:
                stops = ((0.0, (120, 127, 136)), (0.4, (205, 210, 216)), (0.75, (150, 157, 165)), (1.0, (84, 90, 98)))
            for pos_, col in stops:
                rg.setColorAt(pos_, QColor(*col))
            p.fillRect(QRectF(wx, 0.0, float(rim), ext), rg)
        p.setPen(QPen(QColor(24, 27, 31), 1.0))              # тёмный контур снаружи и тёмная тень от кромки внутрь
        p.drawLine(QPointF(x0 + 0.5, 0.0), QPointF(x0 + 0.5, ext))
        p.drawLine(QPointF(x0 + w - 0.5, 0.0), QPointF(x0 + w - 0.5, ext))
        p.setPen(QPen(QColor(0, 0, 0, 120), 1.0))
        p.drawLine(QPointF(lx + 0.5, 0.0), QPointF(lx + 0.5, ext))
        p.drawLine(QPointF(rx - 0.5, 0.0), QPointF(rx - 0.5, ext))
        self._paint_folders(p, QRectF(lx, 0.0, w - 2 * rim, ext))
        sg = QLinearGradient(0.0, ext - 20.0, 0.0, ext)      # передняя стенка отбрасывает тень на папки и дно
        sg.setColorAt(0.0, QColor(0, 0, 0, 0))
        sg.setColorAt(1.0, QColor(0, 0, 0, 150))
        p.fillRect(QRectF(x0, ext - 20.0, w, 20.0), sg)
        tg = QLinearGradient(0.0, 0.0, 0.0, 18.0)            # вверху ящик уходит в шкаф за кромкой окна
        tg.setColorAt(0.0, QColor(0, 0, 0, 175))
        tg.setColorAt(1.0, QColor(0, 0, 0, 0))
        p.fillRect(QRectF(x0, 0.0, w, 18.0), tg)
        p.restore()

    def _paint_folders(self, p, clip):
        p.save()
        p.setClipRect(clip, Qt.ClipOperation.IntersectClip)
        saved_a = self.alpha()
        fx = self.fx()
        for i in range(len(self.folders) - 1, -1, -1):       # от задних к передним
            f = self.folders[i]
            if i and saved_a <= 0.01:
                continue
            y = self.folder_top(i) - 9.0 * f.hover - 78.0 * (1.0 - (1.0 - f.pick) ** 3)
            y -= self.STEP * smooth01(f.slide)
            d = self.torn
            if d is not None and f is d["f"]:
                if d["t"] >= self.TEAR_LIFT:                 # дальше её рисует _paint_torn
                    continue
                y = d["y"] - d["rise"] * smooth01(d["t"] / self.TEAR_LIFT)
            if y + self.FHT < 0.0 or y > self.ext:
                continue
            p.setOpacity(saved_a if i else 1.0)
            self._paint_folder(p, fx, y, f, i)
        p.restore()

    def _paint_plates(self, p):
        """Табличка с названием выезжает из-за приподнятой папки вправо, за борт ящика, на доску."""
        fm = QFontMetrics(self.font)
        saved_a = self.alpha()
        right = self.fx() + self.fwid()
        p.save()
        p.setClipRect(QRectF(right, 0.0, 4000.0, max(0.0, self.ext)), Qt.ClipOperation.IntersectClip)
        for i, f in enumerate(self.folders):
            typing = self.renaming if self.renaming and self.renaming[0] is f else None
            if (f.hover <= 0.01 and not typing) or not f.name or (i and saved_a <= 0.01):
                continue
            y = self.folder_top(i) - 9.0 * f.hover - 78.0 * (1.0 - (1.0 - f.pick) ** 3)
            e = 1.0 if typing else 1.0 - (1.0 - f.hover) ** 3
            room = self.view.viewport().width() - (right + 10.0)
            pw = max(60.0, min(float(self.PW), fm.horizontalAdvance(f.name) + 24.0, room))
            if typing:                                       # растёт вместе с текстом
                pw = max(90.0, min(fm.horizontalAdvance(typing[1]) + 28.0, room))
            pr = QRectF(right - pw + (pw + 8.0) * e, y + 6.0, pw, 26.0)
            p.setOpacity(saved_a if i else 1.0)
            pg = QLinearGradient(0.0, pr.top(), 0.0, pr.bottom())
            pg.setColorAt(0.0, QColor(246, 240, 220))
            pg.setColorAt(1.0, QColor(222, 213, 184))
            p.setPen(QPen(QColor(70, 74, 80), 1.4))
            p.setBrush(pg)
            p.drawRoundedRect(pr, 4, 4)
            p.setPen(QColor(38, 36, 32))
            p.setFont(self.font)
            if typing:
                _, text, caret, selected, bad = typing
                x0, top = pr.left() + 10.0, pr.center().y() - fm.height() / 2.0
                if selected:
                    p.fillRect(QRectF(x0, top, fm.horizontalAdvance(text), fm.height()), QColor(120, 150, 200, 100))
                p.setPen(QColor(175, 30, 30) if bad else QColor(38, 36, 32))
                p.drawText(QPointF(x0, top + fm.ascent()), text)
                x = x0 + fm.horizontalAdvance(text[:caret])
                p.drawLine(QPointF(x, top), QPointF(x, top + fm.height()))
                continue
            p.drawText(pr.adjusted(10, 0, -8, 0), Qt.AlignmentFlag.AlignVCenter | Qt.AlignmentFlag.AlignLeft,
                       fm.elidedText(f.name, Qt.TextElideMode.ElideRight, int(pw - 18)))
        p.restore()

    def _paint_folder(self, p, x, y, f, i, shadow=True):
        fw, fh = self.fwid(), self.FHT
        body = QRectF(x, y + 9.0, fw, fh - 9.0)
        sg = QLinearGradient(0.0, y - 6.0, 0.0, y + 9.0)     # тень папки на ту, что стоит позади
        sg.setColorAt(0.0, QColor(0, 0, 0, 0))
        sg.setColorAt(1.0, QColor(0, 0, 0, 95))
        p.setPen(Qt.PenStyle.NoPen)
        if shadow:
            p.fillRect(QRectF(x - 2.0, y - 6.0, fw + 4.0, 15.0), sg)
        p.setBrush(QColor(168, 129, 64))                     # задняя створка папки темнее передней
        p.drawRoundedRect(QRectF(x + 2.0, y + 5.0, fw - 4.0, 16.0), 3, 3)
        if f.name:                                           # листы торчат из-за кромки папки
            p.setBrush(QColor(222, 217, 200))
            p.drawRoundedRect(QRectF(x + 15.0, y + 1.0, fw - 40.0, 12.0), 2, 2)
            p.setBrush(QColor(236, 232, 218))
            p.drawRoundedRect(QRectF(x + 10.0, y + 3.0, fw - 22.0, 12.0), 2, 2)
            p.setPen(QPen(QColor(90, 84, 70, 70), 1.0))      # строчки текста на верхнем листе
            p.drawLine(QPointF(x + 16.0, y + 7.0), QPointF(x + fw - 32.0, y + 7.0))
            p.drawLine(QPointF(x + 16.0, y + 10.5), QPointF(x + fw - 50.0, y + 10.5))
            p.setPen(Qt.PenStyle.NoPen)
        k = 100 + int(10 * f.hover)
        g = QLinearGradient(0.0, y + 9.0, 0.0, y + fh)
        g.setColorAt(0.0, QColor(228, 195, 122).lighter(k))
        g.setColorAt(1.0, QColor(201, 160, 86).lighter(k))
        path = QPainterPath()
        path.addRoundedRect(body, 5, 5)
        tx = x + (0.0, 0.5, 1.0)[i % 3 if f.tab is None else f.tab] * (fw - 50.0)
        tab = QPainterPath()
        tab.addRoundedRect(QRectF(tx, y, 50.0, 15.0), 4, 4)
        full = path.united(tab)
        p.setPen(QPen(QColor(92, 64, 26, 170), 1.3))
        p.setBrush(g)
        p.drawPath(full)
        p.save()                                             # объём: тёмный низ, светлый левый край, линия сгиба внизу
        p.setClipPath(full)
        bg = QLinearGradient(0.0, y + fh - 16.0, 0.0, y + fh)
        bg.setColorAt(0.0, QColor(70, 44, 10, 0))
        bg.setColorAt(1.0, QColor(70, 44, 10, 70))
        p.fillRect(QRectF(x, y + fh - 16.0, fw, 16.0), bg)
        lg = QLinearGradient(x, 0.0, x + 9.0, 0.0)
        lg.setColorAt(0.0, QColor(255, 244, 205, 70))
        lg.setColorAt(1.0, QColor(255, 244, 205, 0))
        p.fillRect(QRectF(x, y + 9.0, 9.0, fh - 9.0), lg)
        p.setPen(QPen(QColor(110, 78, 30, 120), 1.0))
        p.drawLine(QPointF(x + 4.0, y + fh - 7.5), QPointF(x + fw - 4.0, y + fh - 7.5))
        p.setPen(QPen(QColor(255, 240, 200, 80), 1.0))
        p.drawLine(QPointF(x + 4.0, y + fh - 6.5), QPointF(x + fw - 4.0, y + fh - 6.5))
        p.restore()
        p.setPen(QPen(QColor(255, 244, 205, 120), 1.0))
        p.drawLine(QPointF(x + 6.0, y + 10.5), QPointF(x + fw - 6.0, y + 10.5))
        lab = QRectF(tx + 6.0, y + 3.5, 38.0, 8.0)           # бумажная этикетка на язычке
        p.setPen(QPen(QColor(110, 90, 50, 130), 0.8))
        p.setBrush(QColor(248, 245, 232))
        p.drawRect(lab)
        if f.name:
            p.setPen(QPen(QColor(40, 36, 60, 150), 1.0))
            p.drawLine(QPointF(lab.left() + 3.0, lab.center().y()), QPointF(lab.right() - 8.0, lab.center().y()))
        if f.name is None:                                   # папка с плюсом
            cx, cy = x + fw / 2, body.center().y()
            for off, col in ((1.2, QColor(255, 240, 200, 150)), (0.0, QColor(112, 78, 30, 235))):
                p.setPen(QPen(col, 8.0, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
                p.drawLine(QPointF(cx - 14 + off, cy + off), QPointF(cx + 14 + off, cy + off))
                p.drawLine(QPointF(cx + off, cy - 14 + off), QPointF(cx + off, cy + 14 + off))

        if f.name == DRAFT:
            self._paint_creases(p, x, y + 9.0, fw)

    _mesh = None

    @classmethod
    def _crumple_mesh(cls):
        """Мятая бумага — гранёная: сетка с неровными узлами и «высотой», тон грани зависит от наклона."""
        if cls._mesh is None:
            rnd, cols, rows = random.Random(11), 11, 5
            pts = [[(c / cols + (rnd.uniform(-.38, .38) / cols if 0 < c < cols else 0.0),
                     r / rows + (rnd.uniform(-.38, .38) / rows if 0 < r < rows else 0.0), rnd.uniform(-1, 1))
                    for c in range(cols + 1)] for r in range(rows + 1)]
            mesh = []
            for r in range(rows):
                for c in range(cols):
                    a, b, d, e = pts[r][c], pts[r][c + 1], pts[r + 1][c], pts[r + 1][c + 1]
                    for tri in ((a, b, d), (b, e, d)) if (r + c) % 2 else ((a, b, e), (a, e, d)):
                        shade = ((tri[1][2] - tri[0][2]) * 0.6 + (tri[2][2] - tri[0][2]) * 0.8) * 0.5
                        mesh.append(([(q[0], q[1]) for q in tri], shade))
            cls._mesh = mesh
        return cls._mesh

    def _paint_creases(self, p, x, y, w):
        """Черновик помят: бумага из граней разного тона, тонкие сгибы между ними и загнутый уголок."""
        h = self.FHT - 9.0
        p.save()
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setClipRect(QRectF(x + 1.0, y, w - 2.0, h))
        for pts, shade in self._crumple_mesh():
            poly = QPolygonF([QPointF(x + u * w, y + v * h) for u, v in pts])
            k = max(-1.0, min(1.0, shade))
            p.setBrush(QColor(255, 246, 220, int(58 * k)) if k > 0 else QColor(70, 45, 15, int(-52 * k)))
            p.setPen(QPen(QColor(80, 55, 20, 34), 0.7) if abs(k) > 0.35 else Qt.PenStyle.NoPen)
            p.drawPolygon(poly)
        c = x + w
        p.setClipping(False)
        p.setPen(QPen(QColor(110, 80, 35, 130), 0.8))
        p.setBrush(QColor(238, 220, 172))
        p.drawPolygon(QPolygonF([QPointF(c - 16, y + 1), QPointF(c - 1, y + 15), QPointF(c - 15, y + 14)]))
        p.restore()

    # --- передняя панель: сталь, держатель с карточками «Сохранить», ручка ---

    @staticmethod
    def _floppy(p, c, plus, ink):
        s = 7.0
        body = QPainterPath()                                # дискета со срезанным углом
        body.moveTo(c.x() - s, c.y() - s)
        body.lineTo(c.x() + s - 3.0, c.y() - s)
        body.lineTo(c.x() + s, c.y() - s + 3.0)
        body.lineTo(c.x() + s, c.y() + s)
        body.lineTo(c.x() - s, c.y() + s)
        body.closeSubpath()
        p.setPen(QPen(ink, 1.3))
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawPath(body)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(ink)
        p.drawRect(QRectF(c.x() - 3.5, c.y() - s + 1.0, 6.0, 3.6))      # шторка
        p.setPen(QPen(ink, 1.0))
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawRect(QRectF(c.x() - 4.5, c.y() + 0.6, 9.0, s - 1.8))      # этикетка
        if plus:                                             # «как…»: красный плюсик в углу
            q = QPointF(c.x() + s, c.y() + s)
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(179, 45, 36))
            p.drawEllipse(q, 4.3, 4.3)
            p.setPen(QPen(QColor(255, 244, 225), 1.3, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            p.drawLine(QPointF(q.x() - 2.0, q.y()), QPointF(q.x() + 2.0, q.y()))
            p.drawLine(QPointF(q.x(), q.y() - 2.0), QPointF(q.x(), q.y() + 2.0))

    def _paint_card_btn(self, p, key, r, text, dirty):
        down = self.btn_down == key and self.btn_over
        hot = self.hot_btn == key and self.btn_down is None
        rr = r.translated(0.0, 1.0) if down else r
        g = QLinearGradient(0.0, rr.top(), 0.0, rr.bottom())
        if down:
            g.setColorAt(0.0, QColor(222, 212, 182))
            g.setColorAt(1.0, QColor(200, 188, 154))
        elif hot:
            g.setColorAt(0.0, QColor(255, 252, 240))
            g.setColorAt(1.0, QColor(240, 231, 202))
        else:
            g.setColorAt(0.0, QColor(248, 243, 224))
            g.setColorAt(1.0, QColor(226, 216, 186))
        p.setPen(QPen(QColor(90, 75, 45, 170), 1.0))
        p.setBrush(g)
        p.drawRoundedRect(rr, 2.5, 2.5)
        p.setPen(QPen(QColor(0, 0, 0, 45), 1.0))             # тень от верхней кромки держателя
        p.drawLine(QPointF(rr.left() + 1.5, rr.top() + 1.5), QPointF(rr.right() - 1.5, rr.top() + 1.5))
        ink = QColor(42, 33, 24)
        self._floppy(p, QPointF(rr.left() + 14.0, rr.center().y()), key == "save_as", ink)
        f = typewriter_font(8)
        f.setBold(True)
        room = rr.width() - 30.0
        while f.pointSizeF() > 6.0 and QFontMetrics(f).horizontalAdvance(text) > room:
            f.setPointSizeF(f.pointSizeF() - 0.5)
        p.setFont(f)
        p.setPen(ink)
        p.drawText(QRectF(rr.left() + 25.0, rr.top(), room + 2.0, rr.height()),
                   Qt.AlignmentFlag.AlignVCenter | Qt.AlignmentFlag.AlignLeft,
                   QFontMetrics(f).elidedText(text, Qt.TextElideMode.ElideRight, int(room)))
        if dirty:                                            # красная точка: есть несохранённые правки
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(179, 45, 36))
            p.drawEllipse(QPointF(rr.right() - 6.0, rr.top() + 6.0), 2.8, 2.8)
        if self.flash is not None and self.flash[0] == key:  # штамп «сохранено»
            a = max(0.0, min(1.0, self.flash[1] / 0.45))
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(222, 240, 214, int(235 * a)))
            p.drawRoundedRect(rr, 2.5, 2.5)
            p.setPen(QColor(40, 104, 48, int(255 * a)))
            sf = typewriter_font(8)
            sf.setBold(True)
            p.setFont(sf)
            p.drawText(rr, Qt.AlignmentFlag.AlignCenter, "СОХРАНЕНО \u2713")

    def _paint_panel(self, p):
        pr, w, x0 = self.panel(), self.width(), self.X0
        sh = QLinearGradient(0.0, pr.bottom(), 0.0, pr.bottom() + 9.0)   # контакт панели с доской
        sh.setColorAt(0.0, QColor(0, 0, 0, 120))
        sh.setColorAt(1.0, QColor(0, 0, 0, 0))
        p.fillRect(QRectF(pr.left() + 2.0, pr.bottom(), pr.width() - 4.0, 9.0), sh)
        g = QLinearGradient(0.0, pr.top(), 0.0, pr.bottom())  # шлифованная сталь
        g.setColorAt(0.0, QColor(206, 212, 218))
        g.setColorAt(0.07, QColor(238, 242, 246))
        g.setColorAt(0.13, QColor(184, 190, 197))
        g.setColorAt(0.55, QColor(160, 167, 175))
        g.setColorAt(1.0, QColor(104, 111, 120))
        p.setPen(QPen(QColor(36, 40, 46), 1.3))
        p.setBrush(g)
        p.drawRoundedRect(pr, 5, 5)
        p.setPen(Qt.PenStyle.NoPen)                           # верхняя грань листа: толщина панели
        p.setBrush(QColor(255, 255, 255, 80))
        p.drawRoundedRect(QRectF(pr.left() + 2.0, pr.top() + 1.5, pr.width() - 4.0, 3.2), 1.6, 1.6)
        p.setPen(QPen(QColor(255, 255, 255, 18), 1.0))        # царапины шлифовки
        for k in range(0, int(pr.height()) - 2, 4):
            p.drawLine(QPointF(pr.left() + 3.0, pr.top() + 3.0 + k), QPointF(pr.right() - 3.0, pr.top() + 3.0 + k))
        bev = pr.adjusted(13.0, 5.0, -13.0, -4.0)             # штампованная фаска по периметру лицевой части
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(QColor(0, 0, 0, 60), 1.0))
        p.drawRoundedRect(bev, 3, 3)
        p.setPen(QPen(QColor(255, 255, 255, 105), 1.0))
        p.drawRoundedRect(bev.translated(1.0, 1.0), 3, 3)
        for sx in (pr.left() + 8.5, pr.right() - 8.5):        # заклёпки по углам
            for sy in (pr.top() + 9.0, pr.bottom() - 9.0):
                p.setPen(QPen(QColor(50, 54, 60), 1.0))
                p.setBrush(QColor(140, 146, 154))
                p.drawEllipse(QPointF(sx, sy), 2.9, 2.9)
                p.setPen(QPen(QColor(255, 255, 255, 140), 0.8))
                p.drawPoint(QPointF(sx - 0.9, sy - 0.9))
        # держатель с карточками «Сохранить» / «Сохранить как…» (латунная рамка с бумажными карточками)
        hr_ = self.holder()
        hg = QLinearGradient(0.0, hr_.top(), 0.0, hr_.bottom())
        hg.setColorAt(0.0, QColor(232, 198, 120))
        hg.setColorAt(0.5, QColor(178, 138, 62))
        hg.setColorAt(1.0, QColor(116, 84, 30))
        p.setPen(QPen(QColor(66, 46, 18), 1.2))
        p.setBrush(hg)
        p.drawRoundedRect(hr_, 3, 3)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(38, 30, 20))                        # углубление, в котором лежат карточки
        p.drawRoundedRect(hr_.adjusted(2.0, 2.0, -2.0, -2.0), 2, 2)
        sc = self.view.scene()
        dirty = bool(getattr(sc, "dirty", False))
        rects = self.btn_rects()
        self._paint_card_btn(p, "save", rects["save"], "Save", dirty)
        self._paint_card_btn(p, "save_as", rects["save_as"], "Save as", False)
        # выгравированная надпись
        ef = news_font(7, bold=True)
        p.setFont(ef)
        trect = QRectF(pr.left() + 16.0, pr.bottom() - 21.0, 44.0, 13.0)
        p.setPen(QColor(255, 255, 255, 130))
        p.drawText(trect.translated(0.7, 0.7), Qt.AlignmentFlag.AlignVCenter | Qt.AlignmentFlag.AlignLeft, "ДЕЛА")
        p.setPen(QColor(48, 52, 58, 210))
        p.drawText(trect, Qt.AlignmentFlag.AlignVCenter | Qt.AlignmentFlag.AlignLeft, "ДЕЛА")
        # ручка на двух стойках
        hw, hh = 112.0, 13.0
        hr = QRectF(x0 + w / 2 - hw / 2, pr.bottom() - 8.0 - hh, hw, hh)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(0, 0, 0, 80))
        p.drawRoundedRect(hr.translated(1.0, 3.0), 6.5, 6.5)
        for px in (hr.left() + 4.0, hr.right() - 16.0):       # стойки-крепления
            p.setPen(QPen(QColor(44, 48, 54), 1.0))
            p.setBrush(QColor(112, 119, 128))
            p.drawRoundedRect(QRectF(px, hr.bottom() - 4.0, 12.0, 5.0), 1.5, 1.5)
        hg2 = QLinearGradient(0.0, hr.top(), 0.0, hr.bottom())
        hg2.setColorAt(0.0, QColor(250, 252, 255))
        hg2.setColorAt(0.5, QColor(170, 176, 184))
        hg2.setColorAt(1.0, QColor(96, 102, 110))
        p.setPen(QPen(QColor(50, 54, 60), 1.1))
        p.setBrush(hg2)
        p.drawRoundedRect(hr, 6.5, 6.5)
        p.setPen(QPen(QColor(60, 66, 74, 70), 1.0))           # насечки на хвате
        for k in range(-3, 4):
            gx = hr.center().x() + k * 6.0
            p.drawLine(QPointF(gx, hr.top() + 3.0), QPointF(gx, hr.bottom() - 3.0))
        if self.hot_panel:
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(255, 255, 255, 45))
            p.drawRoundedRect(hr, 6.5, 6.5)


class _PaperEdit(PlainPasteEdit):
    done = None

    def __init__(self, parent):
        super().__init__(parent)
        self.cancelled = self.finished = False
        self.setMaxLength(40)
        self.returnPressed.connect(self.clearFocus)

    def focusOutEvent(self, e):                # editingFinished без правок может не прийти — ловим сам уход
        super().focusOutEvent(e)
        if self.done is not None and e.reason() != Qt.FocusReason.PopupFocusReason:
            self.done()

    def event(self, e):
        if e.type() in (QEvent.Type.ShortcutOverride, QEvent.Type.KeyPress) and e.key() == Qt.Key.Key_Escape:
            if e.type() == QEvent.Type.KeyPress:
                self.cancelled = True
                self.clearFocus()
            e.accept()
            return True
        return super().event(e)


class BoardView(QGraphicsView):
    def __init__(self, scene):
        global ITEM_CACHE_MODE
        super().__init__(scene)
        self.overlays = []                     # дополнения (notebook_plugin.py и т.п.): см. attach_plugins в конце файла
        # вьюпорт на видеокарте включён по умолчанию, --nogl его выключает. Менять viewport нужно до создания
        # дочерних виджетов (старый удаляется вместе с ними)
        self._gl = False
        if "--nogl" not in sys.argv:
            try:
                from PySide6.QtGui import QSurfaceFormat
                from PySide6.QtOpenGLWidgets import QOpenGLWidget
                fmt = QSurfaceFormat()
                samples = 4                            # сглаживание краёв (MSAA); на слабой видеокарте: --msaa=0 или 2
                for arg in sys.argv:
                    if arg.startswith("--msaa=") and arg[7:].isdigit():
                        samples = int(arg[7:])
                fmt.setSamples(_DIAG.gl_samples(samples) if _DIAG else samples)
                gl = QOpenGLWidget()
                gl.setFormat(fmt)
                self.setViewport(gl)
                self._gl = True
                # на OpenGL кэш карточек и скрепок тормозит (проверено по F7 в --perf): с OpenGL он выключен, с --nogl включён
                ITEM_CACHE_MODE = QGraphicsItem.CacheMode.NoCache
                for it in scene.items():
                    if isinstance(it, (Card, ClipItem)):
                        it.setCacheMode(ITEM_CACHE_MODE)
            except Exception as ex:                    # нет OpenGL / модуля: остаёмся на программном вьюпорте
                print(f"[gl] не удалось включить OpenGL-вьюпорт: {ex}", flush=True)
        self.setRenderHints(QPainter.RenderHint.Antialiasing
                            | QPainter.RenderHint.SmoothPixmapTransform)
        # перерисовываем только изменившиеся области. Оверлей (виньетка, лампа, указатель, меню)
        # привязан к окну, а не к сцене, поэтому при сдвиге и зуме вид обновляется целиком
        # (scrollContentsBy, _zoom_tick), а сам оверлей кладётся строго в перерисованную область
        # у OpenGL-вьюпорта (QOpenGLWidget) частичных обновлений нет: он перерисовывается целиком
        self._upd_mode = (QGraphicsView.ViewportUpdateMode.FullViewportUpdate if self._gl
                          else QGraphicsView.ViewportUpdateMode.SmartViewportUpdate)
        self.setViewportUpdateMode(self._upd_mode)
        # CacheBackground не включаем: на каждый сдвиг Qt двигает пиксмап кеша размером с окно, а это стоит
        # ~1-2 мс за вызов на весь экран и ничего не даёт — drawBackground ниже дешёвый (см. замеры --perf, diagnostics.py)
        self.setCacheMode(QGraphicsView.CacheModeFlag.CacheNone)
        self.setTransformationAnchor(QGraphicsView.ViewportAnchor.AnchorUnderMouse)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setFrameShape(QFrame.Shape.NoFrame)
        self.setAcceptDrops(True)
        self.setMouseTracking(True)            # нужно для подсветки при наведении
        self.viewport().setMouseTracking(True)
        self._pan_last = None
        self._pan_acc = QPointF()                          # сдвиг доски копится и применяется раз за пачку событий мыши
        self._pan_pending = False
        self._zoom_cur = self._zoom_tgt = 1.0              # плавный зум: текущий и целевой масштаб
        self._zoom_anchor = (QPoint(), QPointF())          # точка под курсором: в окне и на сцене
        self._zoom_clock = QElapsedTimer()
        self._zoom_timer = QTimer(self)
        self._zoom_timer.setInterval(16)
        self._zoom_timer.timeout.connect(self._zoom_tick)
        self._fly = None                                   # пролёт камеры при загрузке доски: (старт, цель, масштаб старта, масштаб цели, длительность)
        self._fly_clock = QElapsedTimer()
        self._fly_timer = QTimer(self)
        self._fly_timer.setInterval(16)
        self._fly_timer.timeout.connect(self._fly_tick)
        self._ov = None                                    # запечённая виньетка + лампа: (ключ размера, QPixmap)
        self._guide_shown = False                          # рисуется ли сейчас указатель на карточки
        self.guide_skip = None                             # дополнение может задать: на эти карточки общий указатель не целится (группы)
        self._gwant = False                                # указатель должен быть на экране (а _ga — насколько он уже появился)
        self._ga, self._gping, self._ghot = 0.0, 1.0, 0.0  # появление 0..1, кольцо-«пинг» 0..1 (1 — не идёт), подсветка при наведении
        self._gdir, self._gcard = (1.0, 0.0), None         # куда и на какую карточку указывал в последний раз
        self._gpos = QPointF(-100.0, -100.0)               # где нарисован (для клика)
        self._ghover = False
        self._guide_cursor = False
        self._garrive = None                               # к этой карточке летит камера
        self._gring = None                                 # [карточка, t]: кольцо вокруг карточки, к которой прилетели
        self._guide_last = 0.0
        self._guide_clock = QElapsedTimer()
        self._guide_clock.start()
        self._guide_timer = QTimer(self)
        self._guide_timer.setInterval(16)
        self._guide_timer.timeout.connect(self._guide_tick)
        if _DIAG:
            _DIAG.attach(self)                                 # --perf: замеры и горячие клавиши (diagnostics.py)
        scene.changed.connect(self._on_scene_changed)
        self._ghosts = []                      # полароиды под курсором, пока тащим файлы в окно
        self._drag_rest = []                   # файлы сверх лимита призраков
        self.menu = None                       # радиальное меню на зажатом колёсике
        self._menu_clock = QElapsedTimer()
        self._menu_timer = QTimer(self)
        self._menu_timer.setInterval(16)
        self._menu_timer.timeout.connect(self._menu_tick)
        self.folder = None                     # папка текущей доски (None — ещё не сохранена)
        self.history = board_history.History(self, read_board, PhotoCard, DossierCard)
        self._autosave_timer = QTimer(self)
        self._autosave_timer.timeout.connect(self.autosave)
        self._autosave_timer.start(AUTOSAVE_MS)
        for keys, fn in (("Ctrl+S", self.save_board),
                         ("Ctrl+Shift+S", lambda: self.save_board(True)),
                         ("Ctrl+O", self.open_board),
                         ("Ctrl+N", self.new_board),
                         ("F1", lambda: help_sheet.HelpSheet(self, hand_font, marker_font).exec())):
            QShortcut(QKeySequence(keys), self).activated.connect(fn)
        scene.dirtyChanged.connect(self._update_title)
        self._update_title()
        self.search = SearchPanel(self.viewport())      # поиск: плашка сверху, прячется по Esc
        self.search.changed.connect(self._search_changed)
        self.search.close_btn.clicked.connect(self.close_search)
        self._slip = None                                  # бланк поиска в полёте
        self._slip_timer = QTimer(self)
        self._slip_timer.setInterval(16)
        self._slip_timer.timeout.connect(self._slip_tick)
        self.search.hide()
        QShortcut(QKeySequence("Esc"), self).activated.connect(self._escape)
        self.drawer = Drawer(self)                      # шкаф с досками в левом верхнем углу
        scene.dirtyChanged.connect(self.drawer._dirty)  # красная точка на карточке «Сохранить» появляется и гаснет сама
        self._drawer_cursor = False                     # курсор сейчас над шкафом

    # --- дополнения: получают события раньше доски, рисуются поверх неё в экранных координатах ---
    def _plug_fail(self, o, what):
        print(f"[plugin] {type(o).__name__}.{what} упал, дополнение отключено:", flush=True)
        traceback.print_exc()
        if o in self.overlays:
            self.overlays.remove(o)
        self.viewport().update()

    def _plug(self, name, *args):
        """Зовёт метод name у каждого дополнения. True — кто-то съел событие, доске его отдавать не надо."""
        for o in list(self.overlays):
            fn = getattr(o, name, None)
            if fn is None:
                continue
            try:
                if fn(*args):
                    return True
            except Exception:
                self._plug_fail(o, name)
        return False

    def _plug_under(self, p, r):
        """Слой дополнений, который лежит на доске: под ящиком и блокнотом."""
        for o in list(self.overlays):
            fn = getattr(o, "paint_tabs", None)
            if fn is None:
                continue
            p.save()
            try:
                fn(p, r)
            except Exception:
                self._plug_fail(o, "paint")
            finally:
                p.restore()

    def _plug_paint(self, p, r):
        for o in list(self.overlays):
            p.save()
            try:
                o.paint(p, r)
            except Exception:
                self._plug_fail(o, "paint")
            finally:
                p.restore()

    def _plug_each(self, name, *args):
        for o in list(self.overlays):
            fn = getattr(o, name, None)
            if fn is not None:
                try:
                    fn(*args)
                except Exception:
                    self._plug_fail(o, name)

    def overlay_save(self, data):                          # дописать своё в board.json
        self._plug_each("save", data)

    def overlay_load(self, data):                          # прочитать своё из board.json
        self._plug_each("load", data)

    def overlay_reset(self):                               # новая пустая доска
        self._plug_each("reset")

    # --- виньетка и тёплая лампа поверх доски ---
    def _pan_flush(self):
        self._pan_pending = False
        ix, iy = int(self._pan_acc.x()), int(self._pan_acc.y())
        self._pan_acc -= QPointF(ix, iy)                   # дробная часть не теряется
        hb, vb = self.horizontalScrollBar(), self.verticalScrollBar()
        hb.setValue(hb.value() - ix)
        vb.setValue(vb.value() - iy)

    def scrollContentsBy(self, dx, dy):
        # оверлей не едет вместе со сценой, поэтому вид обновляется целиком. В частичных режимах Qt перед этим
        # ещё и копирует пиксели окна на каждый сдвиг — это лишнее, так что на время сдвига включаем полный режим
        self.setViewportUpdateMode(QGraphicsView.ViewportUpdateMode.FullViewportUpdate)
        super().scrollContentsBy(dx, dy)
        self.setViewportUpdateMode(self._upd_mode)
        self.viewport().update()

    def _overlay_pixmap(self, r):
        """Виньетка и лампа одним слоем. Радиальные градиенты на весь экран — дорогая вещь,
        поэтому пекём их один раз на размер окна, а не на каждый кадр."""
        dpr = self.viewport().devicePixelRatioF()
        key = (r.width(), r.height(), dpr)
        if self._ov is None or self._ov[0] != key:
            img = QImage(max(1, math.ceil(r.width() * dpr)), max(1, math.ceil(r.height() * dpr)),
                         QImage.Format.Format_ARGB32_Premultiplied)
            img.setDevicePixelRatio(dpr)
            img.fill(0)
            q = QPainter(img)
            vig = QRadialGradient(QPointF(r.center()), max(r.width(), r.height()) * 0.75)
            vig.setColorAt(0.5, QColor(0, 0, 0, 0))
            vig.setColorAt(1.0, QColor(0, 0, 0, 170))
            q.fillRect(r, vig)
            lamp = QRadialGradient(QPointF(r.width() / 2, -r.height() * 0.1), r.width() * 0.8)
            lamp.setColorAt(0.0, QColor(255, 214, 140, 60))
            lamp.setColorAt(1.0, QColor(255, 214, 140, 0))
            q.fillRect(r, lamp)
            q.end()
            self._ov = (key, QPixmap.fromImage(img))
        return self._ov[1]

    def paintEvent(self, e):
        self._paint_scene(e)
        if self._gl:                                       # QOpenGLWidget: всё рисуем одним painter'ом, оверлей лежит в drawForeground
            return
        p, r = self._paint_overlay(e)
        self._paint_guide(p, r)
        self._paint_ui(p, r)

    def _paint_scene(self, e):
        super().paintEvent(e)

    def _paint_overlay(self, e):
        p = QPainter(self.viewport())
        p.setClipRegion(e.region())                        # оверлей — только поверх перерисованного, иначе он наложится дважды
        r = self.viewport().rect()
        p.drawPixmap(0, 0, self._overlay_pixmap(r))
        return p, r

    def _paint_ui(self, p, r):
        self._plug_under(p, r)
        self.drawer.paint(p, r)
        self._plug_paint(p, r)
        if self.menu is not None:
            self.menu.paint(p, QRectF(r))
        self._paint_slip(p)
        p.end()

    def drawForeground(self, p, rect):
        super().drawForeground(p, rect)
        if not self._gl:                                   # обычный вьюпорт: оверлей рисует paintEvent
            return
        p.save()
        p.resetTransform()                                 # оверлей привязан к окну, а не к сцене
        r = self.viewport().rect()
        p.drawPixmap(0, 0, self._overlay_pixmap(r))
        self._paint_guide(p, r)
        self._plug_under(p, r)
        self.drawer.paint(p, r)
        self._plug_paint(p, r)
        if self.menu is not None:
            self.menu.paint(p, QRectF(r))
        self._paint_slip(p)
        p.restore()

    # --- указатель на ближайшую карточку, когда на экране не видно ни одной ---
    def _guide_pick(self):
        """((dx, dy), карточка): единичный вектор на ближайшую карточку вне групп; None, если хоть одну видно
        (или карточек нет, или все в группах)."""
        view = self.mapToScene(self.viewport().rect()).boundingRect()
        c0 = view.center()
        best, best_d, best_c = None, 1e30, None
        for c in self.scene().cards:
            if not c.isVisible():
                continue
            rc = c.sceneBoundingRect()
            if view.intersects(rc):
                return None                                # хоть одну карточку видно — не потерялись
            if self.guide_skip is not None and self.guide_skip(c):
                continue                                   # карточка в группе: на неё указывает стрелка группы
            v = rc.center() - c0
            d = math.hypot(v.x(), v.y())
            if d < best_d:
                best, best_d, best_c = v, d, c
        if best is None:
            return None
        return (best.x() / (best_d or 1.0), best.y() / (best_d or 1.0)), best_c

    def _guide_dir(self):
        g = self._guide_pick()
        return None if g is None else g[0]

    def _on_scene_changed(self, _rects):
        # при частичной перерисовке указатель сам не появится и не исчезнет: следим за его состоянием
        if (self._guide_dir() is not None) != self._guide_shown:
            self.viewport().update()

    # --- анимация указателя: выскакивает с отскоком и кольцом, сжимается при уходе, отзывается на наведение ---
    def _guide_busy(self):
        goal = 1.0 if self._gwant else 0.0
        return (self._ga != goal or self._gping < 1.0 or self._gring is not None or self._garrive is not None
                or abs(self._ghot - (1.0 if self._ghover else 0.0)) > 0.01)

    def _guide_kick(self):
        if not self._guide_timer.isActive():
            self._guide_last = self._guide_clock.elapsed() / 1000.0
            self._guide_timer.start()
        self.viewport().update()

    def _guide_tick(self):
        now = self._guide_clock.elapsed() / 1000.0
        dt = max(0.0, min(0.05, now - self._guide_last))
        self._guide_last = now
        goal = 1.0 if self._gwant else 0.0
        self._ga = min(goal, self._ga + dt / 0.28) if self._ga < goal else max(goal, self._ga - dt / 0.18)
        if self._gping < 1.0:
            self._gping = min(1.0, self._gping + dt / 0.7)
        tgt = 1.0 if self._ghover else 0.0
        self._ghot += (tgt - self._ghot) * (1.0 - math.exp(-18.0 * dt))
        if abs(self._ghot - tgt) < 0.01:
            self._ghot = tgt
        if self._garrive is not None and self._fly is None:    # камера приехала — вокруг карточки расходится кольцо
            card, self._garrive = self._garrive, None
            if card.scene() is not None:
                self._gring = [card, 0.0]
        if self._gring is not None:
            self._gring[1] += dt / 0.8
            if self._gring[1] >= 1.0:
                self._gring = None
        self.viewport().update()
        if not self._guide_busy():
            self._guide_timer.stop()

    def _guide_hit(self, pos):
        return (self._gwant and self._ga > 0.5 and self._gcard is not None
                and math.hypot(pos.x() - self._gpos.x(), pos.y() - self._gpos.y()) <= 21.0)

    def _guide_go(self):
        """Клик по указателю: камера плавно едет к ближайшей карточке (если мы далеко — заодно приближается)."""
        card = self._gcard
        if card is None or card.scene() is None:
            return
        self._gping = 0.0                                   # отклик на клик
        self._garrive = card
        self.fly_to(card.sceneBoundingRect().center(), max(0.25, min(3.0, max(self.transform().m11(), 1.0))))
        self._guide_kick()

    def _paint_guide(self, p, r):
        pick = self._guide_pick()
        want = pick is not None
        self._guide_shown = want
        if want:
            self._gdir, self._gcard = pick
        if want != self._gwant:
            self._gwant = want
            if want:
                self._gping = 0.0                           # указатель появился — кольцо
            self._guide_kick()
        elif self._guide_busy():
            if not self._guide_timer.isActive():
                self._guide_last = self._guide_clock.elapsed() / 1000.0
                self._guide_timer.start()
        if self._gring is not None and self._gring[0].scene() is not None:
            self._paint_guide_ring(p)
        if self._ga <= 0.01:
            self._gpos = QPointF(-100.0, -100.0)
            return
        dx, dy = self._gdir
        hx, hy = max(1.0, r.width() / 2 - 36), max(1.0, r.height() / 2 - 36)
        t = min(hx / abs(dx) if dx else 1e30, hy / abs(dy) if dy else 1e30)   # где луч упирается в рамку экрана
        pos = QPointF(r.width() / 2 + dx * t, r.height() / 2 + dy * t)
        self._gpos = pos
        hot = self._ghot
        al = min(1.0, self._ga * 2.0)
        k = ease_out_back(max(0.0, min(1.0, self._ga))) * (1.0 + 0.08 * hot)
        p.save()
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.translate(pos)
        if self._gping < 1.0:                               # кольцо расходится от указателя
            e = 1.0 - (1.0 - self._gping) ** 3
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.setPen(QPen(QColor(255, 214, 140, int(170 * (1.0 - self._gping))), 2.0))
            p.drawEllipse(QPointF(0, 0), 19.0 + 26.0 * e, 19.0 + 26.0 * e)
        p.scale(k, k)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(0, 0, 0, int(70 * al)))
        p.drawEllipse(QPointF(1.5, 2.5), 19.0, 19.0)
        p.setBrush(QColor(28 + int(14 * hot), 22 + int(10 * hot), 16, int((215 + 20 * hot) * al)))
        p.setPen(QPen(QColor(255, 214, 140, int((210 + 45 * hot) * al)), 1.8 + 0.7 * hot))
        p.drawEllipse(QPointF(0, 0), 19.0, 19.0)
        p.rotate(math.degrees(math.atan2(dy, dx)))
        arrow = QPainterPath(QPointF(10, 0))
        for q in ((-5, -8), (-2, 0), (-5, 8)):
            arrow.lineTo(QPointF(*q))
        arrow.closeSubpath()
        p.setPen(QPen(QColor(255, 214, 140, int(255 * al)), 1.2, Qt.PenStyle.SolidLine,
                      Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.setBrush(QColor(255, 214, 140, int(255 * al)))
        p.drawPath(arrow)
        p.restore()

    def _paint_guide_ring(self, p):
        """Камера приехала к карточке: вокруг неё расходится янтарное кольцо, чтобы было видно, куда попали."""
        card, t = self._gring
        e = 1.0 - (1.0 - t) ** 3
        grow = e * 24.0
        poly = self.viewportTransform().map(
            QPolygonF(card.mapToScene(QRectF(-2 - grow, -2 - grow, card.w + 4 + 2 * grow, card.h + 4 + 2 * grow))))
        p.save()
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(QColor(255, 214, 140, int(200 * (1.0 - t))), 2.4))
        p.drawPolygon(poly)
        p.restore()

    # --- поиск ---
    def _search_home(self):
        return QPoint((self.viewport().width() - self.search.width()) // 2, -14)   # лист — в 18 px от верха

    def _place_search(self):
        if self._slip is None:
            self.search.move(self._search_home())

    def resizeEvent(self, e):
        super().resizeEvent(e)
        self._place_search()
        self.drawer.on_resize()
        self._plug("resize")

    def leaveEvent(self, e):
        super().leaveEvent(e)
        self.drawer.hover_at(None)
        self._plug("leave")

    def open_search(self, src=None):
        flying = self._slip is not None and self._slip["opening"]
        if flying or (self._slip is None and self.search.isVisible()):
            self.search.edit.setFocus()
            self.search.edit.selectAll()
            return
        home = self._search_home()
        end = QPointF(home) + QPointF(self.search.width() / 2, self.search.height() / 2)
        src = QPointF(src) if src is not None else QPointF(end.x(), -60.0)
        self._slip = {"pm": self.search.snapshot(), "from": src, "to": end, "t": 0.0, "opening": True}
        self.search.move(-3000, -3000)                     # пока летит, настоящий ждёт за кадром и уже ловит ввод
        self.search.show()
        self.search.raise_()
        self.search.edit.setFocus()
        self._slip_clock = time.monotonic()
        self._slip_timer.start()

    def _slip_tick(self):
        a, now = self._slip, time.monotonic()
        dt, self._slip_clock = min(0.05, now - self._slip_clock), now
        a["t"] = min(1.0, a["t"] + dt / (0.40 if a["opening"] else 0.22))
        if a["t"] >= 1.0:
            if a["opening"]:                               # сначала ставим настоящий, потом убираем картинку
                self.search.move(self._search_home())
                self.search.repaint()
            self._slip = None
            self._slip_timer.stop()
        self.viewport().update()

    def _paint_slip(self, p):
        a = self._slip
        if a is None:
            return
        t = a["t"]
        e = ease_in_out(t)
        if a["opening"]:                                   # летит из лупы по дуге и растёт всю дорогу
            center = a["from"] + (a["to"] - a["from"]) * e - QPointF(0, math.sin(e * math.pi) * 36)
            bump = math.sin((t - 0.75) / 0.25 * math.pi) * 0.035 if t > 0.75 else 0.0     # лёгкий толчок в конце
            scale, tilt, alpha = 0.12 + 0.88 * e + bump, -8.0 * (1.0 - e), min(1.0, t * 4)
        else:                                              # сжимается и пропадает
            center, scale, tilt, alpha = a["to"], 1.0 - 0.9 * e, 6.0 * e, 1.0 - e
        p.save()
        p.resetTransform()
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        p.setOpacity(alpha)
        p.translate(center)
        p.rotate(tilt)
        p.scale(scale, scale)
        w, h = self.search.width(), self.search.height()
        p.drawPixmap(QPointF(-w / 2, -h / 2), a["pm"])
        p.restore()

    def _search_changed(self):
        self.search.set_info(self.scene().run_search(self.search.edit.text(), self.search.kinds()))

    def _escape(self):
        if self.scene().editing is not None:                  # Esc сначала заканчивает ввод в досье
            self.scene().end_edit()
            return
        self.close_search()
        self.drawer.close()

    def close_search(self):
        shown = self.search.isVisible()
        if shown:
            home = self._search_home()
            end = QPointF(home) + QPointF(self.search.width() / 2, self.search.height() / 2)
            self._slip = {"pm": self.search.snapshot(), "from": end, "to": end, "t": 0.0, "opening": False}
            self._slip_clock = time.monotonic()
            self._slip_timer.start()
            self.viewport().repaint()                      # картинка уже лежит под бланком — прячем без моргания
        self.search.hide()
        self.search.reset()
        self.scene().clear_search()
        self.setFocus()

    # --- зум и панорама ---
    def wheelEvent(self, e):
        if self.drawer.captures(e.position()):               # над шкафом колесо листает папки, а не зумит доску
            self.drawer.wheel(e.position(), e.angleDelta().y() or e.angleDelta().x())
            e.accept()
            return
        if self._plug("wheel", e):
            e.accept()
            return
        spt = self.mapToScene(e.position().toPoint())
        for it in self.scene().items(spt):                   # над списком полей досье колесо листает его, а не зумит доску
            if isinstance(it, Card) and not it.dying:
                if isinstance(it, DossierCard) and it.wheel(it.mapFromScene(spt), e.angleDelta().y()):
                    e.accept()
                    return
                break
        self._fly_stop()                                   # крутят колесо — пролёт камеры отменяется
        if not self._zoom_timer.isActive():                # анимации нет — стартуем от реального масштаба
            self._zoom_cur = self._zoom_tgt = self.transform().m11()
        ip = e.position().toPoint()
        self._zoom_anchor = (ip, self.mapToScene(ip))      # точка сцены под курсором должна остаться на месте
        self._zoom_tgt = max(0.25, min(3.0, self._zoom_tgt * 1.15 ** (e.angleDelta().y() / 120.0)))
        if not self._zoom_timer.isActive():
            self._zoom_clock.restart()
            self._zoom_timer.start()
        e.accept()

    def _zoom_tick(self):
        dt = min(0.05, self._zoom_clock.restart() / 1000.0)
        m = self.transform().m11()
        if abs(m - self._zoom_cur) > 1e-6:                 # масштаб сменили снаружи (загрузка доски и т.п.)
            self._zoom_cur = self._zoom_tgt = m
        ratio = self._zoom_tgt / self._zoom_cur
        done = abs(math.log(ratio)) < 0.0008
        z = self._zoom_tgt if done else self._zoom_cur * ratio ** (1.0 - math.exp(-dt / 0.06))
        self._zoom_cur = z
        anchor = self.transformationAnchor()
        self.setTransformationAnchor(QGraphicsView.ViewportAnchor.NoAnchor)   # якорь держим сами
        self.setTransform(QTransform.fromScale(z, z))
        self.setTransformationAnchor(anchor)
        ip, sp = self._zoom_anchor
        d = self.mapFromScene(sp) - ip
        hb, vb = self.horizontalScrollBar(), self.verticalScrollBar()
        hb.setValue(hb.value() + d.x())
        vb.setValue(vb.value() + d.y())
        self.viewport().update()
        if done:
            self._zoom_timer.stop()

    # --- плавный пролёт камеры (загрузка доски) ---
    def _cam_set(self, center, zoom):
        anchor = self.transformationAnchor()
        self.setTransformationAnchor(QGraphicsView.ViewportAnchor.NoAnchor)   # центр держим сами
        self.setTransform(QTransform.fromScale(zoom, zoom))
        self.setTransformationAnchor(anchor)
        self.centerOn(center)
        self.viewport().update()

    def fly_to(self, center, zoom):
        """Камера плавно переезжает в точку сцены center с масштабом zoom, а не прыгает туда.
        Время зависит от расстояния и от того, насколько меняется зум."""
        self._zoom_timer.stop()                            # доезд колёсика зума не должен мешать
        z0 = self.transform().m11()
        self._zoom_cur = self._zoom_tgt = z0
        a = self.mapToScene(self.viewport().rect().center())
        b = QPointF(center)
        dist = math.hypot(b.x() - a.x(), b.y() - a.y()) * min(z0, zoom)      # расстояние в px экрана
        dz = abs(math.log(zoom / z0))
        if dist < 1.0 and dz < 1e-3:                       # и так на месте
            self._fly_stop()
            self._cam_set(b, zoom)
            return
        dur = max(FLY_MIN, min(FLY_MAX, FLY_MIN + dist / 4000.0 + dz * 0.35))
        self._fly = (a, b, z0, zoom, dur)
        self._fly_clock.restart()
        self._fly_timer.start()

    def _fly_stop(self):
        self._fly = None
        self._fly_timer.stop()

    def _fly_tick(self):
        if self._fly is None:
            self._fly_timer.stop()
            return
        a, b, z0, z1, dur = self._fly
        t = min(1.0, self._fly_clock.elapsed() / 1000.0 / dur)
        e = t * t * t * (t * (6 * t - 15) + 10)            # smootherstep: мягкий разгон и торможение
        z = z0 * (z1 / z0) ** e                            # зум меняем по лог-шкале, чтобы он ощущался равномерным
        self._cam_set(QPointF(a.x() + (b.x() - a.x()) * e, a.y() + (b.y() - a.y()) * e), z)
        if t >= 1.0:
            self._fly_stop()

    def mousePressEvent(self, e):
        if self._tag_click(e):
            return
        if self.drawer.busy:                                   # шкаф доигрывает выбор — доску не трогаем
            e.accept()
            return
        if self._plug("mouse_press", e):
            e.accept()
            return
        if e.button() == Qt.MouseButton.MiddleButton and self.drawer.shown() and not self.drawer.busy:
            n = self.drawer.folder_at(e.position())            # колёсико по папке — меню с корзиной
            if n:                                              # 0 — папка с плюсом
                self.menu = RadialMenu(e.position(), self.mapToScene(e.position().toPoint()),
                                       [MenuItem("rename", "rename", 270, "Переименовать"),
                                        MenuItem("trash", "trash", 90, "Удалить")],
                                       self.drawer.folders[n].name, self.scene().thread_color,
                                       QRectF(self.viewport().rect()))
                self._menu_clock.restart()
                self._menu_timer.start()
                e.accept()
                return
        if e.button() == Qt.MouseButton.LeftButton and self._guide_hit(e.position()):   # клик по указателю на карточки
            self._guide_go()
            e.accept()
            return
        ed = self.scene().editing
        if ed is not None and ed not in self.items(e.position().toPoint()):   # клик мимо досье — ввод закончен
            self.scene().end_edit()
        if e.button() == Qt.MouseButton.LeftButton:
            if self.drawer.captures(e.position()):
                self.drawer.press(e.position())
                e.accept()
                return
            if self.drawer.shown():                            # клик мимо открытого шкафа закрывает его
                self.drawer.close()
                e.accept()
                return
        if (e.button() == Qt.MouseButton.LeftButton and (self.menu is None or not self.menu.opening)
                and self.scene().clip_click(self.mapToScene(e.position().toPoint()))):
            e.accept()                                         # клик по силуэту скрепки — ставим её
            return
        if e.button() == Qt.MouseButton.RightButton:           # правая кнопка — двигать доску
            self._zoom_tgt = self._zoom_cur                    # панорама обрывает доезд зума
            self._fly_stop()                                   # и пролёт камеры
            self._pan_last = e.position()
            self.viewport().setCursor(Qt.CursorShape.ClosedHandCursor)
            e.accept()
            return
        if e.button() == Qt.MouseButton.MiddleButton:          # колёсико — радиальное меню
            self._open_menu(e)
            e.accept()
            return
        super().mousePressEvent(e)

    def mouseMoveEvent(self, e):
        if self._plug("mouse_move", e):
            e.accept()
            return
        if e.buttons() == Qt.MouseButton.NoButton:             # наведение на указатель «карточки потерялись»
            hov = self._guide_hit(e.position())
            if hov != self._ghover:
                self._ghover = hov
                self._guide_kick()
                if hov:
                    self.viewport().setCursor(Qt.CursorShape.PointingHandCursor)
                    self._guide_cursor = True
                elif self._guide_cursor:
                    self._guide_cursor = False
                    self.viewport().unsetCursor()
        d = self.drawer
        if d.btn_down is not None:                             # держат нажатой карточку «Сохранить» на панели шкафа
            d.btn_track(e.position())
            e.accept()
            return
        if d.drag is not None:                                 # тянут за ручку шкафа
            d.drag_to(e.position())
            e.accept()
            return
        if self._pan_last is None and self.menu is None and e.buttons() == Qt.MouseButton.NoButton:
            over = d.captures(e.position())
            d.hover_at(e.position() if over else None)
            if over:
                self.viewport().setCursor(Qt.CursorShape.PointingHandCursor
                                          if d.hot is not None or d.hot_panel or d.hot_btn is not None
                                          else Qt.CursorShape.ArrowCursor)
                self._drawer_cursor = True
                e.accept()
                return
            if self._drawer_cursor:
                self._drawer_cursor = False
                self.viewport().unsetCursor()
        if self.menu is not None and self.menu.opening:
            if bool(e.buttons() & Qt.MouseButton.MiddleButton):
                self._menu_hover(e.position())
                if self.scene().preview is not None:           # нитка в руке тянется за курсором и дальше
                    super().mouseMoveEvent(e)
                e.accept()
                return
            self._close_menu(False)                            # колёсико уже отпущено (потеряли фокус и т.п.)
        if self._pan_last is not None:
            self._pan_acc += e.position() - self._pan_last
            self._pan_last = e.position()
            if not self._pan_pending:                          # мышь шлёт события чаще, чем рисуются кадры: двигаем один раз
                self._pan_pending = True
                QTimer.singleShot(0, self._pan_flush)
            e.accept()
            return
        super().mouseMoveEvent(e)
        if e.buttons() == Qt.MouseButton.NoButton:
            sc = self.scene()
            sc.set_hover_thread(sc.thread_at(self.mapToScene(e.position().toPoint())))

    def mouseReleaseEvent(self, e):
        if self._plug("mouse_release", e):
            e.accept()
            return
        if e.button() == Qt.MouseButton.LeftButton and self.drawer.btn_down is not None:
            self.drawer.release_btn(e.position())
            e.accept()
            return
        if e.button() == Qt.MouseButton.LeftButton and self.drawer.drag is not None:
            self.drawer.release(e.position())
            e.accept()
            return
        if e.button() == Qt.MouseButton.MiddleButton and self.menu is not None:
            self._menu_hover(e.position())                     # быстрый взмах: берём точку отпускания
            self._close_menu(True)
            e.accept()
            return
        if e.button() == Qt.MouseButton.RightButton and self._pan_last is not None:
            self._pan_last = None
            self.viewport().unsetCursor()
            e.accept()
            return
        super().mouseReleaseEvent(e)

    # --- радиальное меню на колёсике ---
    def _open_menu(self, e):
        sc = self.scene()
        if any(c.dragging for c in sc.cards):      # карточку держат в руке — меню не нужно
            return
        vp = e.position()
        spos = self.mapToScene(vp.toPoint())
        items = [MenuItem("color", k, a, THREAD_COLORS[k]["name"])              # справа: цвета
                 for k, a in (("red", -MENU_ARC), ("yellow", 0), ("blue", MENU_ARC))]
        target = None
        if sc.preview is None:                      # пока тянем нитку — только цвета
            for k, a, label in (("note", 180 + MENU_ARC, "Записка"),      # слева: карточки — та же дуга, что и у цветов, зеркально
                                ("news", 180, "Газета"),
                                ("dossier", 180 - MENU_ARC, "Досье")):
                items.append(MenuItem(k, k, a, label))
            items.append(MenuItem("search", "search", -90, "Поиск"))             # сверху: поиск
            target = sc.thread_at(spos)
            if target is None:
                for it in sc.items(spos):
                    if isinstance(it, Card) and not it.dying:
                        target = it
                        break
            if target is not None:                  # снизу: корзина
                items.append(MenuItem("trash", "trash", 90, "Удалить"))
        self.menu = RadialMenu(vp, spos, items, target, sc.thread_color,
                               QRectF(self.viewport().rect()), sc.preview is not None)
        self._menu_clock.restart()
        self._menu_timer.start()

    def _menu_hover(self, pos):
        m = self.menu
        if m is None or not m.opening:
            return
        m.cursor = QPointF(pos)
        it = m.item_at(pos)
        if it is not m.hover:
            m.hover = it
            if it is not None and it.kind == "color":    # цвет применяется сразу при наведении
                m.current = it.key
                self.scene().set_thread_color(it.key)
            self.viewport().update()

    def _menu_tick(self):
        dt = min(self._menu_clock.restart() / 1000.0, 0.05)
        m = self.menu
        if m is None or not m.advance(dt):
            self.menu = None
            self._menu_timer.stop()
        self.viewport().update()

    def _close_menu(self, apply):
        m = self.menu
        if m is None or not m.opening:
            return
        m.opening = False
        if not apply:
            m.hover = None
        it = m.hover
        m.pin_zoom = self.transform().m11()
        if apply and it is not None and it.kind != "color":
            self._menu_action(m, it)
        self.viewport().update()

    def _menu_action(self, m, it):
        sc = self.scene()
        if it.kind == "rename":
            name = m.target
            QTimer.singleShot(0, lambda: self.rename_board(name))
            return
        if it.kind == "trash":
            if isinstance(m.target, Thread):
                sc.remove_thread(m.target, True)
            elif isinstance(m.target, Card):
                m.target.die_into = self.mapToScene(m.item_pos(it).toPoint())
                sc.remove_card(m.target, True)
            elif isinstance(m.target, str):                    # папка в ящике: спрашиваем уже после отпускания
                name = m.target
                QTimer.singleShot(0, lambda: self.delete_board(name))
        elif it.kind == "search":
            src = m.item_pos(it)                                  # бланк вылетает из лупы
            QTimer.singleShot(0, lambda: self.open_search(src))
        elif it.kind in ("note", "news", "dossier"):
            pin = self.mapToScene(m.center.toPoint())             # булавка меню станет булавкой карточки
            src = self.mapToScene(m.item_pos(it).toPoint())
            kind = it.kind
            QTimer.singleShot(0, lambda: self._spawn_card(kind, pin, src))   # диалог — уже после отпускания

    def _spawn_card(self, kind, pos, src=None):
        if kind == "dossier":
            card = DossierCard()
        elif kind == "note":
            card = NoteCard("")
        else:
            card = NewsCard("", "")
        sc = self.scene()
        if src is None:                                       # двойной клик: падает сверху, как раньше
            sc.add_card(card, pos, animate=True)
        else:                                                 # из меню: pos — место булавки
            zoom = self.transform().m11()
            sc.add_card(card, pos + QPointF(0, card.h / 2 - PIN_Y))
            card.start_fly(src, 24 / zoom, zoom)
        if kind == "dossier":                                 # пустое досье: сразу можно печатать фамилию
            card.begin_edit(("fio", "surname"))
        else:                                                 # бросишь пустой — исчезнет
            card.fresh = True
            card.begin_edit("head") if kind == "news" else card.begin_edit()

    # --- двойной клик: подпись нитки / новая записка на пустом месте ---
    _label_edit = None

    def mouseDoubleClickEvent(self, e):
        if self._tag_click(e):
            return
        if self._plug("mouse_press", e):                      # второй щелчок по дополнению — тоже нажатие
            e.accept()
            return
        if self._guide_hit(e.position()):                     # второй щелчок по указателю — не новая записка
            e.accept()
            return
        if e.button() == Qt.MouseButton.LeftButton:
            pt = e.position().toPoint()
            sc = self.scene()
            t = sc.thread_at(self.mapToScene(pt))
            if t is not None:
                self.edit_label(t)
                return
            if not any(isinstance(i, Card) and not i.dying for i in self.items(pt)):
                self._spawn_card("note", self.mapToScene(pt))
                return
        super().mouseDoubleClickEvent(e)

    def edit_label(self, t):
        """Печатаем прямо на бирке: Enter или клик мимо — готово, Esc — отмена, пустая — убирается."""
        sc = self.scene()
        before = t.label
        ed = _PaperEdit(self.viewport())      # сам спрятан за краем: берёт на себя клавиши, выделение и буфер
        ed.setText(before)
        ed.setGeometry(-1000, -1000, 200, 30)
        blink = QTimer(ed)

        def show(*_):
            if ed.finished or t.scene() is not sc:
                return
            a = ed.selectionStart()
            t.caret, t.caret_on = ed.cursorPosition(), True
            t.sel = (a, a + len(ed.selectedText())) if a >= 0 else (0, 0)
            t.set_label(ed.text())
            t.update()
            blink.start(530)

        def flash():
            t.caret_on = not t.caret_on
            t.update()

        def done():
            if ed.finished:
                return
            ed.finished = True
            blink.stop()
            text = before if ed.cancelled else ed.text().strip()
            t.caret = None
            if t.scene() is sc:
                t.set_label(text)
                t.update()
                if text != before:
                    sc.mark_dirty()
            ed.hide()
            ed.deleteLater()
            self._label_edit = None

        blink.timeout.connect(flash)
        ed.textChanged.connect(show)
        ed.cursorPositionChanged.connect(show)
        ed.selectionChanged.connect(show)
        ed.done = done
        ed.thread_item = t
        self._label_edit = ed
        ed.show()
        ed.setFocus()
        show()

    def _tag_click(self, e):
        """Щелчок по бирке во время ввода ставит каретку, а не завершает ввод."""
        ed = self._label_edit
        if ed is None or not hasattr(ed, "thread_item") or e.button() != Qt.MouseButton.LeftButton:
            return False
        t = ed.thread_item
        c, ang = t._tag
        pt = self.mapToScene(e.position().toPoint()) - c
        pt = QTransform().rotate(-ang).map(pt)
        if abs(pt.x()) > t._lw / 2 or abs(pt.y()) > t._lh / 2:
            return False
        fm, x = QFontMetrics(t._font), pt.x() + t._lw / 2 - 8
        ed.setCursorPosition(min(range(len(ed.text()) + 1),
                                 key=lambda i: abs(fm.horizontalAdvance(ed.text()[:i]) - x)))
        e.accept()
        return True

    # --- сохранение / загрузка ---
    in_draft = False                            # открытая безымянная доска и есть черновик

    def autosave(self):
        """Тихо сохраняет доску; безымянную — в черновик. Пока что-то тащат или печатают — ждёт."""
        if self.scene().dirty and not self.history.busy():
            self._flush()

    def _flush(self):
        sc, folder = self.scene(), self.folder
        if folder is None:
            folder = BOARDS_DIR / DRAFT
            if not self.in_draft and (folder / "board.json").is_file():
                return False                        # чужой черновик не затираем
        try:
            write_board(sc, self, folder)
        except OSError as ex:                       # доска остаётся «несохранённой», попробуем снова
            print(f"[autosave] {ex}", flush=True)
            return False
        if self.folder is None:
            self.in_draft = True
            self._repoint(folder)
            remember_last(DRAFT)
        sc.reset_dirty()
        self._update_title()
        return True

    def _repoint(self, folder):
        """Картинки карточек теперь берутся из этой папки (старую можно убирать)."""
        for card in self.scene().cards:
            c = card.photo if isinstance(card, DossierCard) else card
            if isinstance(c, PhotoCard) and c.image_path is not None:
                new = folder / "images" / f"{c.uid}{c.image_path.suffix.lower()}"
                if new.is_file():
                    c.image_path = new

    def _free_draft(self):
        """Перед новой доской: что делать с прежним черновиком. False — передумали."""
        draft = BOARDS_DIR / DRAFT
        if not (draft / "board.json").is_file():
            return True
        answer = paper_dialog.ask(self, "Черновик занят", "В черновике остались записи. Что с ними сделать?",
                                  [("Сохранить", "save"), ("Выкинуть", "drop"), ("Отмена", "cancel")],
                                  cancel="cancel")
        if answer == "drop":
            QFile.moveToTrash(str(draft))
        elif answer == "save":
            def check(t):
                n = safe_name(t)
                if not n or n == DRAFT or (BOARDS_DIR / n).exists():
                    return "err", "Нужно свободное название."
                return None

            text = paper_dialog.ask_text(self, "Сохранить черновик", "Название доски:", "", ok="Сохранить", check=check)
            if text is None:
                return False
            try:
                draft.rename(BOARDS_DIR / safe_name(text))
            except OSError as ex:
                paper_dialog.notice(self, "Черновик", f"Не получилось:\n{ex}")
                return False
            self._repoint(BOARDS_DIR / safe_name(text))
        else:
            return False
        if draft.exists():                       # убрать не вышло: оставляем всё как было
            return False
        self.in_draft = False
        return True

    def _update_title(self):
        name = self.folder.name if self.folder else "без названия"
        star = "*" if self.scene().dirty else ""
        self.setWindowTitle(f"Доска расследований — {name}{star}")

    def save_board(self, save_as=False):
        sc = self.scene()
        if self.folder is None or save_as:
            def check(t):
                n = safe_name(t)
                if not n or n == DRAFT:
                    return "err", "Нужно какое-нибудь название."
                if (BOARDS_DIR / n).exists() and BOARDS_DIR / n != self.folder:
                    return "warn", f"Доска «{n}» уже есть."
                return None

            default = self.folder.name if self.folder else ""
            text = paper_dialog.ask_text(self, "Сохранить доску", "Название доски:", default, ok="Сохранить",
                                         check=check, warn_ok="Перезаписать")
            if text is None:
                return False
            folder = BOARDS_DIR / safe_name(text)
        else:
            folder = self.folder
        try:
            write_board(sc, self, folder)
        except OSError as ex:
            paper_dialog.notice(self, "Сохранение", f"Не получилось сохранить:\n{ex}")
            return False
        self.folder = folder
        if self.in_draft:                                     # черновик получил имя и больше не нужен
            self._repoint(folder)
            QFile.moveToTrash(str(BOARDS_DIR / DRAFT))
            self.in_draft = False
        remember_last(folder.name)
        sc.reset_dirty()
        self._update_title()
        return True

    def _confirm_discard(self):
        """True — можно закрывать/заменять текущую доску."""
        if self.folder is None and (self.in_draft or self.scene().dirty) and self._flush():
            return True                                       # всё лежит в черновике, спрашивать не о чем
        if not self.scene().dirty:
            return True
        answer = paper_dialog.ask(self, "Несохранённые изменения", "Сохранить доску перед закрытием?",
                                  [("Сохранить", "save"), ("Не сохранять", "discard"), ("Отмена", "cancel")],
                                  cancel="cancel")
        if answer == "save":
            return self.save_board()
        return answer == "discard"

    def new_board(self):
        if not self._confirm_discard() or not self._free_draft():
            return
        self._reset_board()

    def drawer_choose(self, name):
        """Выбрана папка в шкафу (name=None — папка с плюсом). Сначала убеждаемся, что доску вообще можно открыть,
        потом предлагаем сохранить текущую; возвращаем действие, которое выполнится, когда шкаф закроется,
        или None, если открыть нельзя / пользователь передумал."""
        folder = None if name is None else BOARDS_DIR / name
        if folder is not None:
            try:
                read_board_json(folder)
            except (OSError, ValueError) as ex:              # битую доску не трогаем, пока старая ещё на месте
                QMessageBox.critical(self, "Открытие", f"Не получилось открыть доску:\n{ex}")
                return None
        if not self._confirm_discard():
            return None
        if folder is None and not self._free_draft():
            return
        then = self._reset_board if folder is None else (lambda: self.load_folder(folder))
        return lambda: self._fly_away(then)

    def rename_board(self, name):
        """Новое название печатается прямо на табличке папки. Enter или клик мимо — готово, Esc — отмена."""
        drawer = self.drawer
        f = next((x for x in drawer.folders if x.name == name), None)
        if f is None or drawer.busy:
            return
        ed = _PaperEdit(self.viewport())
        ed.setMaxLength(80)                      # как у safe_name: длинное имя не должно обрезаться
        ed.setText(name)
        ed.selectAll()
        ed.setGeometry(-1000, -1000, 200, 30)

        def taken():
            n = safe_name(ed.text())
            return not n or n == DRAFT or (n.lower() != name.lower() and (BOARDS_DIR / n).exists())

        def show(*_):
            drawer.renaming = (f, ed.text(), ed.cursorPosition(), ed.hasSelectedText(), taken())
            self.viewport().update()

        def done():
            if ed.finished:
                return
            ed.finished = True
            new, bad = safe_name(ed.text()), taken()
            drawer.renaming, drawer.busy = None, False
            self._label_edit = None
            ed.hide()
            ed.deleteLater()
            if not ed.cancelled and not bad and new != name:
                current = self.folder == BOARDS_DIR / name or (name == DRAFT and self.in_draft)
                try:
                    (BOARDS_DIR / name).rename(BOARDS_DIR / new)
                except OSError as ex:
                    paper_dialog.notice(self, "Переименование", f"Не получилось:\n{ex}")
                    return
                f.name = new
                if current:
                    self.folder, self.in_draft = BOARDS_DIR / new, False
                    self._repoint(self.folder)
                    self._update_title()
                if read_last() == name:
                    remember_last(new)
            drawer.wake()
            self.viewport().update()

        ed.done = done
        ed.textChanged.connect(show)
        ed.cursorPositionChanged.connect(show)
        self._label_edit, drawer.busy, drawer.hot = ed, True, None
        ed.show()
        ed.setFocus()
        show()

    def delete_board(self, name):
        """Убирает доску из шкафа в корзину системы (оттуда её можно вернуть)."""
        if self.drawer.busy:
            return
        folder = BOARDS_DIR / name
        current = self.folder == folder or (name == DRAFT and self.in_draft)
        text = f"Доска «{name}» отправится в корзину."
        if current:
            text += " Она сейчас открыта: доска очистится, несохранённые правки пропадут."
        answer = paper_dialog.ask(self, "Удалить доску?", text,
                                  [("Удалить", "delete"), ("Отмена", "cancel")], cancel="cancel")
        if answer != "delete":
            return
        QFile.moveToTrash(str(folder))
        if folder.exists():                                   # навсегда сами не стираем
            paper_dialog.notice(self, "Удаление", "Не получилось убрать в корзину. Возможно, файлы чем-то заняты.")
            return
        if current:
            self._reset_board()
        if read_last() == name:
            remember_last("")
        self.drawer.tear(name)
        self.viewport().update()

    def _fly_away(self, then):
        """Старая доска улетает: карточки, нитки и скрепки играют свои анимации удаления, потом выполняется then
        (новая доска / загрузка). Про сохранение уже спросили, а пока это идёт, доска заблокирована (drawer.busy),
        так что правки между вопросом и сменой доски появиться не могут."""
        sc = self.scene()
        vis = self.mapToScene(self.viewport().rect()).boundingRect()
        old = self.folder
        for c in list(sc.cards):                             # то, что за экраном, анимировать незачем
            sc.remove_card(c, vis.intersects(c.sceneBoundingRect()))

        def finish():
            try:
                ok = then()
                if ok is False:                              # новую не открыли — возвращаем прежнюю с диска
                    if old is not None:
                        self.load_folder(old)
                    else:
                        sc.reset_dirty()
            finally:
                self.drawer.busy = False

        QTimer.singleShot(int(1000 * (max(DIE_TIME, GROW_TIME, CLIP_TIME) + 0.1)), finish)

    def _reset_board(self):
        self._fly_stop()
        self.close_search()
        sc = self.scene()
        sc.loading = True
        sc.clear_all()
        sc.loading = False
        sc.reset_dirty()
        self.history.reset()
        self.in_draft = False
        self.folder = None
        self.overlay_reset()
        self.resetTransform()
        self.centerOn(0, 0)
        self._update_title()

    def open_board(self):
        if not self._confirm_discard():
            return
        names = list_boards()
        if not names:
            QMessageBox.information(self, "Открыть доску", "Сохранённых досок пока нет.")
            return
        name, ok = QInputDialog.getItem(self, "Открыть доску", "Доска:", names, 0, False)
        if ok:
            self.load_folder(BOARDS_DIR / name)

    def load_folder(self, folder, fly=True):
        self.close_search()
        try:
            restored = read_board(self.scene(), self, folder, intro=True, fly=fly)
        except (OSError, ValueError) as ex:      # битый json тоже ValueError
            QMessageBox.critical(self, "Открытие", f"Не получилось открыть доску:\n{ex}")
            return False
        self.history.reset()
        self.in_draft = folder.name == DRAFT
        self.folder = None if self.in_draft else folder
        remember_last(folder.name)
        self._update_title()
        if restored:                             # board.json был битый — открыта прошлая копия, автосохранение его починит
            QTimer.singleShot(0, lambda: paper_dialog.notice(
                self, "Открытие", "Файл доски оказался повреждён, открыто предыдущее сохранение (board.json.bak)."))
        return True

    def closeEvent(self, e):
        if self._confirm_discard():
            if self.folder is not None:
                remember_last(self.folder.name)
            e.accept()
        else:
            e.ignore()

    # --- картинки: перетаскивание файлов и Ctrl+V ---
    def _place_ghosts(self, pos):
        for i, g in enumerate(self._ghosts):          # курсор держит карточку за верх, у булавки
            g.setPos(pos - QPointF(g.w / 2, 34) + QPointF(i * 28, i * 28))
            g._sync()
            g.moved.emit()

    def _clear_ghosts(self):
        sc = self.scene()
        sc.photo_drag_end()
        if self._ghosts:
            sc.loading = True                         # отмена перетаскивания не должна считаться правкой
            for g in self._ghosts:
                g.dragging = False
                sc.remove_card(g)
            sc.loading = False
        self._ghosts, self._drag_rest = [], []

    def dragEnterEvent(self, e):
        self._clear_ghosts()
        mime = e.mimeData()
        formats = {bytes(f).decode().lower() for f in QImageReader.supportedImageFormats()}
        images, rest = [], []                         # [(картинка, путь или None)], пути сверх лимита
        for url in mime.urls():
            if not url.isLocalFile():
                continue
            path = url.toLocalFile()
            if path.rsplit(".", 1)[-1].lower() not in formats:
                continue
            if len(images) < MAX_GHOSTS:
                img = read_image(path, PhotoCard.PHOTO * 2)
                if not img.isNull():
                    images.append((img, path))
            else:
                rest.append(path)
        if not images and mime.hasImage():            # картинка без файла (например, из браузера)
            data = mime.imageData()
            if isinstance(data, QImage) and not data.isNull():
                images.append((data, None))
        if not images:
            e.ignore()
            return
        sc = self.scene()
        pos = self.mapToScene(e.position().toPoint())
        sc.loading = True                             # пока не отпустили — это не правка доски
        for img, path in images:
            g = PhotoCard(img, path)
            g.dragging = True                         # физика наклона и подъёма как при обычном таскании
            g.appear = 0.0                            # проявляется под курсором и всплывает над доской
            g.setOpacity(0.0)
            g.shadow.setOpacity(0.0)
            sc.add_card(g, pos)
            self._ghosts.append(g)
        sc.loading = False
        self._drag_rest = rest
        self._place_ghosts(pos)
        for g in self._ghosts:
            g._last_x = g.pos().x()
            g.clock.restart()
            g.timer.start()
        e.acceptProposedAction()

    def dragMoveEvent(self, e):
        if self._ghosts:
            self._place_ghosts(self.mapToScene(e.position().toPoint()))
            self.scene().photo_drag_over(self._ghosts[0])     # первый снимок так же ныряет в слот досье
            e.acceptProposedAction()
        else:
            e.ignore()

    def dragLeaveEvent(self, e):
        self._clear_ghosts()
        super().dragLeaveEvent(e)

    def dropEvent(self, e):
        if not self._ghosts:
            e.ignore()
            return
        sc = self.scene()
        pos = self.mapToScene(e.position().toPoint())
        sc.photo_drop(self._ghosts[0])                # над слотом досье — первый снимок ложится туда
        for g in self._ghosts:                        # отпустил — остальные падают на доску и шлёпаются
            g.dragging = False
            if not g.attaching:
                g.vel = random.choice((-1, 1)) * random.uniform(50.0, 90.0)
        n = len(self._ghosts)
        for path in self._drag_rest:                  # файлы сверх лимита призраков — обычные карточки
            img = read_image(path, PhotoCard.PHOTO * 2)
            if not img.isNull():
                sc.add_card(PhotoCard(img, path), pos + QPointF(n * 28, n * 28), animate=True)
                n += 1
        self._ghosts, self._drag_rest = [], []
        sc.mark_dirty()
        e.acceptProposedAction()

    def _paste_point(self):
        """Куда ложится вставка: под курсор, если он над доской, иначе в центр окна."""
        vp = self.viewport()
        pt = vp.mapFromGlobal(QCursor.pos())
        if not vp.rect().contains(pt):
            pt = vp.rect().center()
        return self.mapToScene(pt)

    def _paste(self):
        """Ctrl+V: файлы-картинки -> полароиды; картинка из буфера -> полароид; просто текст -> записка."""
        sc = self.scene()
        clip = QGuiApplication.clipboard()
        mime = clip.mimeData()
        if mime is None:
            return
        pos = self._paste_point()
        added, files = 0, False
        for url in mime.urls():                                       # файлы, скопированные в проводнике
            if not url.isLocalFile():
                continue
            files = True
            if added >= MAX_PASTE:
                break
            path = url.toLocalFile()
            img = read_image(path, PhotoCard.PHOTO * 2)
            if not img.isNull():
                sc.add_card(PhotoCard(img, path), pos + QPointF(added * 28, added * 28), animate=True)
                added += 1
        if files:                                                     # скопировали файлы (хоть и не картинки) — текст не трогаем
            return
        if mime.hasImage():
            img = clip.image()
            if not img.isNull():
                sc.add_card(PhotoCard(img), pos, animate=True)
                return
        if mime.hasText():
            text = clean_paste_text(clip.text())
            if text:
                sc.add_card(NoteCard(text), pos, animate=True)

    def keyPressEvent(self, e):
        if self.drawer.busy:
            return
        ed = self.scene().editing
        if ed is not None:                                    # печатаем в поле досье
            ed.key_press(e)
            return
        if self._plug("key_press", e):
            return
        if e.key() == Qt.Key.Key_Delete:
            card = self.scene().hover_card
            if card is not None and not (self._drawer_cursor or self.drawer.shown()):   # под шкафом карточку не трогаем
                self.scene().remove_card(card, True)
            return
        if e.matches(QKeySequence.StandardKey.Paste):
            if not (self._drawer_cursor or self.drawer.shown()):      # под шкафом вставлять некуда
                self._paste()
            return
        super().keyPressEvent(e)


# ---------- демо-содержимое, чтобы сразу было что потрогать ----------
# ---------- сохранение и загрузка ----------
RESERVED = {"CON", "PRN", "AUX", "NUL", *(f"COM{i}" for i in range(1, 10)),
            *(f"LPT{i}" for i in range(1, 10))}


def clean_paste_text(s):
    """Текст из буфера -> текст записки: переводы строк по-человечески, без управляющих символов, не длиннее NOTE_MAX."""
    s = s.replace("\r\n", "\n").replace("\r", "\n").replace("\t", "    ")
    s = "".join(ch for ch in s if ch.isprintable() or ch == "\n")
    s = "\n".join(line.rstrip() for line in s.split("\n"))
    s = re.sub(r"\n{3,}", "\n\n", s).strip()
    return s[:NOTE_MAX].rstrip()


def replace_file(tmp, dest):
    """os.replace с парой повторов: на Windows файл на миг может держать антивирус или синхронизатор."""
    for attempt in range(5):
        try:
            os.replace(tmp, dest)
            return
        except PermissionError:
            if attempt == 4:
                raise
            time.sleep(0.05 * (attempt + 1))


def atomic_write_text(path, text):
    """Пишет файл через временный рядом: целиком, с fsync, потом подмена. Сбой посреди записи старый файл не трогает."""
    path = Path(path)
    tmp = path.with_name(path.name + ".tmp")
    try:
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(text)
            f.flush()
            os.fsync(f.fileno())
        replace_file(tmp, path)
    finally:
        try:
            tmp.unlink()                              # после удачной подмены его уже нет
        except OSError:
            pass


def save_json_atomic(path, data):
    """board.json атомарно; прошлое (живое) сохранение остаётся рядом как board.json.bak."""
    path = Path(path)
    text = json.dumps(data, ensure_ascii=False, indent=2)
    if path.is_file():
        try:
            old = path.read_text(encoding="utf-8")
            if isinstance(json.loads(old), dict):     # битую копию в запас не кладём, чтобы не затереть хорошую
                atomic_write_text(path.with_name(path.name + ".bak"), old)
        except (OSError, ValueError):
            pass
    atomic_write_text(path, text)


def read_board_json(folder):
    """(данные, из_копии). Битый board.json -> пробуем board.json.bak. Бросает OSError/ValueError, если не вышло ни там, ни там."""
    main = folder / "board.json"
    try:
        data = json.loads(main.read_text(encoding="utf-8"))
        if not isinstance(data, dict):
            raise ValueError("board.json имеет неверный формат")
        return data, False
    except (OSError, ValueError) as ex:
        try:
            data = json.loads((folder / "board.json.bak").read_text(encoding="utf-8"))
        except (OSError, ValueError):
            raise ex
        if not isinstance(data, dict):
            raise ex
        print(f"[load] {main} не читается ({ex}), взято board.json.bak", flush=True)
        return data, True


def read_image(path, shrink=None):
    """Читает картинку с учётом EXIF-поворота (фото с телефона иначе лежат боком).
    shrink — нужная короткая сторона: тогда большое фото декодируется сразу уменьшенным."""
    r = QImageReader(str(path))
    r.setAutoTransform(True)
    if shrink:
        try:
            size = r.size()
            short = min(size.width(), size.height())
            if size.isValid() and short > shrink * 1.2 and not r.transformation():
                k = shrink / short                    # без EXIF-поворота масштаб безопасен
                r.setScaledSize(QSize(max(1, round(size.width() * k)),
                                      max(1, round(size.height() * k))))
        except Exception:
            pass                                     # что-то не так — читаем целиком
    return r.read()


def safe_name(name):
    """Превращает введённое название в безопасное имя папки для Windows."""
    name = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", name).strip().rstrip(". ")
    if name.upper() in RESERVED:
        name += "_"
    return name[:80]


def list_boards():
    items = []
    if BOARDS_DIR.is_dir():
        for d in BOARDS_DIR.iterdir():
            f = d / "board.json"
            if d.is_dir() and f.is_file():
                items.append((f.stat().st_mtime, d.name))
    return [name for _, name in sorted(items, reverse=True)]     # свежие сверху


def remember_last(name):
    try:
        atomic_write_text(BOARDS_DIR / ".last", name)
    except OSError:
        pass


def read_last():
    try:
        return (BOARDS_DIR / ".last").read_text(encoding="utf-8").strip()
    except OSError:
        return ""


def write_board(board, view, folder):
    """boards/<имя>/board.json + boards/<имя>/images/*. Бросает OSError при проблемах."""
    img_dir = folder / "images"
    img_dir.mkdir(parents=True, exist_ok=True)
    cards, keep = [], set()
    for card in sorted(board.cards, key=lambda c: c.zValue()):    # порядок = порядок наложения
        d = card.to_dict()
        if isinstance(card, PhotoCard):
            name = card.store_image(img_dir)
            d["image"] = f"images/{name}"
            keep.add(name)
        elif isinstance(card, DossierCard) and card.photo is not None:     # прикреплённое фото лежит в файле досье
            name = card.photo.store_image(img_dir)
            d["photo"]["image"] = f"images/{name}"
            keep.add(name)
        cards.append(d)
    center = view.mapToScene(view.viewport().rect().center())
    data = {
        "version": 1,
        "view": {"center": [center.x(), center.y()], "zoom": view.transform().m11()},
        "cards": cards,
        "threads": [{"a": t.a.uid, "b": t.b.uid, "color": t.color_key, "label": t.label,
                     "len": round(t.length, 1) if t.length else None}
                    for t in board.threads],
        "clips": [{"owner": c.owner.uid, "other": c.other.uid, "kind": c.kind,
                   "pos": [round(c.pos.x(), 2), round(c.pos.y(), 2)], "ang": round(c.ang, 2)}
                  for c in board.clips],
    }
    view.overlay_save(data)                               # дополнения дописывают в файл своё
    save_json_atomic(folder / "board.json", data)         # через временный файл + запасная копия .bak
    for f in img_dir.iterdir():                           # убираем картинки удалённых карточек
        if f.is_file() and f.name not in keep:
            try:
                f.unlink()
            except OSError:
                pass


CARD_FACTORIES = {}      # типы карточек от дополнений: kind -> функция(d, folder) -> карточка


def make_card(d, folder):
    kind = d["type"]
    if kind == "note":
        card = NoteCard(str(d["text"]))
    elif kind == "news":
        card = NewsCard(str(d.get("headline", "")), str(d.get("text", "")))
    elif kind == "dossier":
        card = DossierCard.from_dict(d)
        ph = d.get("photo")
        if isinstance(ph, dict):
            try:
                photo, _pos = make_card({**ph, "type": "photo"}, folder)
                card.attach_photo(photo)
            except (KeyError, TypeError, ValueError, OSError):
                pass                                          # битое фото не должно убивать само досье
    elif kind == "photo":
        path = (folder / d["image"]).resolve()
        if folder.resolve() not in path.parents:          # путь не должен вылезать из папки доски
            raise ValueError("bad image path")
        img = read_image(path, PhotoCard.PHOTO * 2)
        missing = img.isNull()
        card = PhotoCard(missing_photo() if missing else img, path, missing, str(d.get("caption", "")))
    else:
        make = CARD_FACTORIES.get(kind)
        if make is None:
            raise ValueError(kind)
        card = make(d, folder)
    card.uid = str(d["id"])
    card.on_uid()
    card.rest = float(d.get("rest", 0.0))
    card.ang = card.rest
    card.setRotation(card.rest)
    x, y = d["pos"]
    return card, QPointF(float(x), float(y))


def saved_len(v):
    try:
        v = float(v)
    except (TypeError, ValueError):
        return None
    return v if v > 0 else None


def read_board(board, view, folder, intro=False, fly=None):
    if fly is None:
        fly = intro                                        # по умолчанию камера летит, когда играет интро
    # сначала разбираем файл: если он битый, текущая доска остаётся нетронутой
    data, restored = read_board_json(folder)
    cards = sorted((d for d in data.get("cards", []) if isinstance(d, dict)),
                   key=lambda d: d.get("z", 0))
    board.loading = True
    try:
        board.clear_all()
        by_uid = {}
        for i, d in enumerate(cards):
            try:
                card, top_left = make_card(d, folder)
            except (KeyError, TypeError, ValueError, OSError):
                continue                                   # битую карточку пропускаем
            board.add_card(card, top_left + QPointF(card.w / 2, card.h / 2),
                           animate=intro, delay=min(i * 0.06, 1.0))      # карточки сыплются по очереди
            by_uid[card.uid] = card
        base = min(len(cards) * 0.06, 1.0) + DROP_TIME + 0.1 if intro else 0.0
        for j, t in enumerate(data.get("threads", [])):      # а когда упали — протягиваются нитки
            a, b = by_uid.get(t.get("a")), by_uid.get(t.get("b"))
            if a is not None and b is not None and a is not b:
                board.toggle_thread(a, b, t.get("color", "red"), str(t.get("label", "")),
                                    animate=intro, delay=base + min(j * 0.12, 1.2),
                                    length=saved_len(t.get("len")))
        for j, c in enumerate(data.get("clips", [])):        # скрепки щёлкают уже на упавших карточках
            if not isinstance(c, dict):
                continue
            a, b = by_uid.get(c.get("owner")), by_uid.get(c.get("other"))
            try:
                x, y = c["pos"]
                pos, ang = QPointF(float(x), float(y)), float(c["ang"])
            except (KeyError, TypeError, ValueError):
                continue
            if a is not None and b is not None and a is not b:
                board.add_clip(a, b, pos, ang, str(c.get("kind", "cross")),
                               animate=intro, delay=base + 0.15 + min(j * 0.1, 0.8))
    finally:
        board.loading = False
    board.reset_dirty()
    if restored:
        board.mark_dirty()                                 # диск и доска разошлись: пусть автосохранение перепишет board.json
    view.overlay_load(data)
    v = data.get("view", {})
    zoom = max(0.25, min(3.0, float(v.get("zoom", 1.0))))
    cx, cy = v.get("center", [0, 0])
    if fly:                                                # при открытии доски камера плавно переезжает на сохранённое место
        view.fly_to(QPointF(float(cx), float(cy)), zoom)
    else:
        view.resetTransform()
        view.scale(zoom, zoom)
        view.centerOn(float(cx), float(cy))
    return restored


def missing_photo():
    img = QImage(400, 400, QImage.Format.Format_ARGB32)
    p = QPainter(img)
    p.fillRect(img.rect(), QColor("#2a2a2e"))
    p.setPen(QColor("#9a9aa2"))
    p.setFont(hand_font(26))
    p.drawText(QRectF(0, 0, 400, 400), Qt.AlignmentFlag.AlignCenter, "ФАЙЛ\nПОТЕРЯН")
    p.end()
    return img


def placeholder_photo():
    img = QImage(400, 400, QImage.Format.Format_ARGB32)
    p = QPainter(img)
    g = QLinearGradient(0, 0, 400, 400)
    g.setColorAt(0, QColor("#38424f"))
    g.setColorAt(1, QColor("#10141a"))
    p.fillRect(img.rect(), g)
    p.setPen(QColor("#8794a6"))
    p.setFont(hand_font(26))
    p.drawText(QRectF(0, 0, 400, 400), Qt.AlignmentFlag.AlignCenter, "ПОДОЗРЕВАЕМЫЙ\n№1")
    p.end()
    return img


def add_demo(board):
    photo = board.add_card(PhotoCard(placeholder_photo()), QPointF(-20, -10), animate=True)
    note1 = board.add_card(NoteCard("Зажми колёсико мыши — вылетит меню: цвет нитки, "
                                    "новая записка или газета, корзина. F1 — Помощь по управлению."),
                           QPointF(-290, -60), animate=True, delay=0.10)
    note2 = board.add_card(NoteCard("Двойной клик по нитке — подпись. Зажми карточку на секунду, "
                                    "не двигая, — подсветится вся цепочка."),
                           QPointF(260, 40), animate=True, delay=0.20)
    news = board.add_card(NewsCard("ПРОПАЛ ИНКАССАТОР",
                                   "Последний раз его видели возле старой типографии. "
                                   "Свидетели путаются в показаниях."),
                          QPointF(-10, 290), animate=True, delay=0.30)
    board.toggle_thread(photo, note1, "red", animate=True, delay=0.75)
    board.toggle_thread(photo, note2, "yellow", "видел его", animate=True, delay=0.90)
    board.toggle_thread(photo, news, "blue", animate=True, delay=1.05)


# Диагностика (--perf, --samples=N, BOARD_PERF) подключается только по запросу — см. diagnostics.py
_DIAG = None
if os.environ.get("BOARD_PERF") or any(a == "--perf" or a.startswith("--samples=") for a in sys.argv):
    import diagnostics as _DIAG
    _DIAG.install(globals())


PLUGINS = ("notebook_plugin", "groups_plugin")      # дополнения: файлы рядом с board.py, в каждом функция create(view)


def attach_plugins(view):
    """Подключает дополнения. Нет файла или он сломан — доска просто работает без него."""
    # дополнения делают `from board import Card, ...`: пусть это будет тот же самый модуль, а не вторая его копия
    sys.modules.setdefault("board", sys.modules[__name__])
    for name in PLUGINS:
        try:
            mod = importlib.import_module(name)
            view.overlays.append(mod.create(view))
        except ModuleNotFoundError as ex:
            if ex.name != name:                              # самого файла нет — нормально; а нет его зависимости — нет
                print(f"[plugin] {name}: {ex}", flush=True)
        except Exception:
            print(f"[plugin] {name} не подключён:", flush=True)
            traceback.print_exc()


def main():
    app = QApplication(sys.argv)
    BOARDS_DIR.mkdir(exist_ok=True)
    board = Board()
    view = BoardView(board)
    attach_plugins(view)
    view.resize(1280, 800)
    view.show()
    view.centerOn(0, 0)
    last = read_last()
    folder = BOARDS_DIR / last if last else None
    if not (folder is not None and (folder / "board.json").is_file() and view.load_folder(folder, fly=False)):   # на старте камера встаёт сразу, без пролёта
        add_demo(board)                  # сохранённых досок нет — показываем демо
        board.reset_dirty()              # нетронутое демо не считается "несохранённым"
        view._update_title()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
