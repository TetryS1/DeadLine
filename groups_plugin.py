import math

from PySide6.QtCore import QElapsedTimer, QPointF, QRectF, Qt, QTimer
from PySide6.QtGui import (QColor, QFont, QFontMetrics, QGuiApplication, QImage, QKeySequence, QLinearGradient, QPainter,
                           QPainterPath, QPen, QPixmap, QPolygonF, QRadialGradient)

from board import (MENU_CLOSE, MENU_DIST, MENU_OPEN, Card, _draw_menu_object, clamp01, clipboard_text, draw_held_pin,
                   ease_in_out, hand_font)

# прежние восемь «гуашевых» цветов, только ярче: бирюза, слива, олива, синий, терракота, розовый, сирень, охра
PALETTE = ((74, 184, 166), (182, 102, 166), (156, 178, 70), (88, 140, 208),
           (228, 114, 80), (226, 130, 170), (146, 132, 210), (212, 154, 78))
PAPER = (236, 226, 196)      # цвет бумаги: малярный скотч ярлычка — смесь цвета группы с ней
PAD_G = 26.0                 # отступ рамки от карточек (в единицах сцены)
NAME_MAX = 40                # самое длинное название группы
ARROW_R = 19.0               # радиус кружка-стрелки
ARROW_MARGIN = 36.0          # как далеко от края окна стоит центр стрелки
ARROW_GAP = 46.0             # минимальное расстояние между стрелками вдоль края
DRAG_MIN = 6.0               # на сколько надо сдвинуть мышь, чтобы это было выделение, а не клик
FLASH_TIME, GHOST_TIME = 0.7, 0.55
TWINE_TAN = (190, 160, 108)  # цвет пеньки; к нему подмешивается цвет группы
TWINE_TINT = 0.82            # сколько цвета группы в бечёвке (0 — чистая пенька, 1 — цвет группы)
TWINE_OCTAGON = False         # False — рамка прямоугольная, 4 булавки; True — восьмиугольник по карточкам, до 8 булавок
TWINE_W = 3.6                # толщина бечёвки (px сцены, масштабируется вместе с доской)
PIN_R = 7.5                  # радиус шляпки булавки
MERGE = 10.0                 # две вершины ближе этого — на них одна булавка
START = 4                    # с какой вершины бечёвка начинает наматываться и в какую втягивается (4 — верхний левый угол)
LEG_BASE, LEG_PER_PX = 0.09, 0.00045   # сколько едет бечёвка от булавки до булавки: база + за каждый px
PAUSE = 0.07                 # сколько замирает на булавке
MAX_WIND = 1.8               # дольше этого намотка не длится, как бы ни была велика группа
TAIL = 0.25                  # после намотки садится ярлычок
LAND_PAUSE = 0.2             # при загрузке доски: сколько ждать после того, как упала последняя карточка группы
PIN_TIME = 0.26              # сколько булавка втыкается
NORMALS = tuple((math.cos(math.radians(45.0 * i)), math.sin(math.radians(45.0 * i))) for i in range(8))
SQ2 = math.sqrt(2.0)


def pal(ci, a=255):
    c = QColor(*PALETTE[ci % len(PALETTE)])
    c.setAlpha(max(0, min(255, int(a))))
    return c


def ease_out(x):
    x = max(0.0, min(1.0, x))
    return 1.0 - (1.0 - x) ** 3


def ease_back(x):
    """Быстро вперёд, с лёгким перелётом и возвратом."""
    x = max(0.0, min(1.0, x))
    c1 = 1.70158
    return 1.0 + (c1 + 1.0) * (x - 1.0) ** 3 + c1 * (x - 1.0) ** 2


def smooth(x):
    x = max(0.0, min(1.0, x))
    return x * x * (3.0 - 2.0 * x)


def tint(c, a=255, k=TWINE_TINT):
    """Цвет бечёвки: пенька с примесью цвета группы."""
    t = TWINE_TAN
    out = QColor(int(t[0] + (c.red() - t[0]) * k), int(t[1] + (c.green() - t[1]) * k), int(t[2] + (c.blue() - t[2]) * k))
    out.setAlpha(max(0, min(255, int(a))))
    return out


def _meet(a, da, b, db):
    """Точка пересечения прямых a·p = da и b·p = db."""
    det = a[0] * b[1] - a[1] * b[0]
    return ((da * b[1] - db * a[1]) / det, (a[0] * db - b[0] * da) / det)


def dop_vertices(pts, pad, octagon=TWINE_OCTAGON):
    """Контур бечёвки вокруг точек pts (сцена) с отступом pad: 8 вершин по кругу, начиная с правой нижней стороны.
    По умолчанию — прямоугольник: диагональные стороны упираются ровно в углы, соседние вершины совпадают, и булавок
    остаётся 4 (лишние прячутся). С octagon=True диагонали подрезают углы по карточкам, булавок до 8.
    Число вершин всегда 8, поэтому у каждой своя пружинка и при перетаскивании ничего не перескакивает."""
    d = [0.0] * 8
    for i in range(0, 8, 2):
        d[i] = max(NORMALS[i][0] * x + NORMALS[i][1] * y for x, y in pts) + pad
    for i in range(1, 8, 2):
        if octagon:
            d[i] = max(NORMALS[i][0] * x + NORMALS[i][1] * y for x, y in pts) + pad * SQ2
        else:
            cx, cy = _meet(NORMALS[i - 1], d[i - 1], NORMALS[(i + 1) % 8], d[(i + 1) % 8])
            d[i] = NORMALS[i][0] * cx + NORMALS[i][1] * cy
    return [_meet(NORMALS[i], d[i], NORMALS[(i + 1) % 8], d[(i + 1) % 8]) for i in range(8)]


def loop_len(P):
    return sum(math.hypot(P[i][0] - P[i - 1][0], P[i][1] - P[i - 1][1]) for i in range(8))


def pin_fracs(P, start=START):
    """Какая доля длины бечёвки от булавки start до каждой булавки (по хордам); индекс — номер вершины."""
    tot = loop_len(P)
    order = [(start + k) % 8 for k in range(8)]
    out, acc = [0.0] * 8, 0.0
    for k, i in enumerate(order):
        if k:
            acc += math.hypot(P[i][0] - P[order[k - 1]][0], P[i][1] - P[order[k - 1]][1])
        out[i] = acc / tot if tot > 1e-6 else 0.0
    return out


def wind_plan(P, vis):
    """Расписание намотки: бечёвка едет от булавки к булавке (только настоящим булавкам, совпавшие вершины не в счёт),
    на каждой замирает. Возвращает (булавки по порядку, доля пути у каждой + 1.0, секунды на участок, пауза, всего секунд)."""
    fr, tot = pin_fracs(P), loop_len(P)
    stops = [(START + k) % 8 for k in range(8) if vis[(START + k) % 8] > 0.5] or [START]
    pos = [fr[i] for i in stops] + [1.0]
    times = [LEG_BASE + LEG_PER_PX * max(0.0, pos[k + 1] - pos[k]) * tot for k in range(len(stops))]
    total = sum(times) + PAUSE * (len(stops) - 1)
    k = MAX_WIND / total if total > MAX_WIND else 1.0
    return stops, pos, [t * k for t in times], PAUSE * k, total * k


def wind_front(plan, t):
    """Где бечёвка через t секунд после начала: (доля пройденного пути, булавки, которые уже втыкаются)."""
    stops, pos, times, pause, _total = plan
    reached = {stops[0]}
    for k in range(len(stops)):
        nxt = stops[(k + 1) % len(stops)]
        if t < times[k]:
            u = t / times[k] if times[k] > 1e-6 else 1.0
            if u > 0.45:
                reached.add(nxt)                              # булавка втыкается чуть раньше, чем бечёвка до неё доедет
            return pos[k] + (pos[k + 1] - pos[k]) * smooth(u), reached
        t -= times[k]
        reached.add(nxt)
        if k + 1 < len(stops):
            if t < pause:
                return pos[k + 1], reached
            t -= pause
    return 1.0, reached


def twine_polyline(P, cen, amp, wt, start=START):
    """Бечёвка ломаной через 8 булавок P (по кругу, замкнутая, начиная с вершины start). Между булавками она чуть
    выгибается наружу от центра cen; amp (0..1) — дрожь, wt — её фаза."""
    out = [QPointF(P[start][0], P[start][1])]
    for k in range(8):
        i = (start + k) % 8
        ax, ay = P[i]
        bx, by = P[(i + 1) % 8]
        dx, dy = bx - ax, by - ay
        ln = math.hypot(dx, dy)
        if ln < 0.5:
            continue
        nx, ny = -dy / ln, dx / ln
        if nx * ((ax + bx) / 2.0 - cen[0]) + ny * ((ay + by) / 2.0 - cen[1]) < 0.0:
            nx, ny = -nx, -ny                                  # нормаль смотрит наружу
        h = min(ln * 0.02, 3.5) + amp * min(ln * 0.09, 15.0) * math.sin(wt + i * 1.9)
        n = max(2, min(26, int(ln / 14.0)))
        for j in range(1, n + 1):
            t = j / n
            sag = h * 4.0 * t * (1.0 - t)
            out.append(QPointF(ax + dx * t + nx * sag, ay + dy * t + ny * sag))
    return out


def path_upto(pts, frac):
    """Путь по ломаной от её начала на долю frac длины."""
    path = QPainterPath(pts[0])
    if frac >= 0.999:
        for q in pts[1:]:
            path.lineTo(q)
        return path
    total = sum(math.hypot(pts[i + 1].x() - pts[i].x(), pts[i + 1].y() - pts[i].y()) for i in range(len(pts) - 1))
    left = total * max(0.0, frac)
    for i in range(1, len(pts)):
        a, b = pts[i - 1], pts[i]
        seg = math.hypot(b.x() - a.x(), b.y() - a.y())
        if seg >= left:
            if seg > 1e-6 and left > 0.0:
                t = left / seg
                path.lineTo(QPointF(a.x() + (b.x() - a.x()) * t, a.y() + (b.y() - a.y()) * t))
            return path
        path.lineTo(b)
        left -= seg
    return path


def tape_path(rect, d=1.7):
    """Полоска малярного скотча: края слева и справа рваные зубчиком."""
    n = 5
    x0, x1, y0, y1 = rect.left(), rect.right(), rect.top(), rect.bottom()
    path = QPainterPath()
    path.moveTo(x0, y0)
    path.lineTo(x1, y0)
    for i in range(1, n + 1):
        path.lineTo(x1 + (d if i % 2 else 0.0), y0 + (y1 - y0) * i / n)
    path.lineTo(x0, y1)
    for i in range(n - 1, 0, -1):
        path.lineTo(x0 - (d if i % 2 else 0.0), y0 + (y1 - y0) * i / n)
    path.closeSubpath()
    return path


class Group:
    def __init__(self, name, ci, uids, fresh=False, hold=False):
        self.name, self.ci, self.uids = name, ci, set(uids)
        self.fresh = fresh                  # бечёвка наматывается (новая группа или загрузка доски)
        self.hold = hold                    # загрузка доски: ждём, пока упадут карточки группы, и только потом наматываем
        self.land_at = None
        self.want_edit = None               # "new" / "rename": как бечёвка домотается, на ярлычке начнётся ввод названия
        self.tgt = None                     # где должны стоять 8 булавок: [(x, y)] в сцене
        self.vis = [1.0] * 8                # нужна ли булавка (на совпавших вершинах — одна): 1 или 0
        self.p = None                       # где булавки сейчас (едут пружинкой): [[x, y]]
        self.v = None                       # их скорости
        self.ps = [1.0] * 8                 # плавная «видимость» булавки
        self.age = [None] * 8 if fresh else [1.0] * 8   # посадка булавки: None — бечёвка ещё не дошла, 0 -> 1 — втыкается
        self.born = 0.0 if fresh else 1.0   # намотка 0 -> 1 (по ней садится ярлычок)
        self.born_t = 0.0                   # сколько секунд идёт намотка
        self.front = 0.0                    # какую долю контура бечёвка уже проехала
        self.wind_total = 0.0               # сколько секунд ей ехать
        self.wob = 0.0                      # дрожь бечёвки 1 -> 0
        self.wt = 0.0                       # фаза дрожи
        self.cen = (0.0, 0.0)               # центр группы: стрелки целятся в него, бечёвка выгибается от него
        self.cards = []
        self.away = False                   # ни одной карточки группы не видно
        self.was_away = False
        self.drag = False                   # кто-то из группы сейчас в руке
        self.glide = 0.0                    # после смены состава булавки едут помедленнее и мягче
        self.prev_ci, self.cfade = ci, 0.0  # плавная смена цвета
        self.arr = 0.0                      # стрелка: 0 нет .. 1 есть
        self.ping = 1.0                     # кольцо вокруг стрелки 0 -> 1 (1 — не идёт)
        self.rope = None                    # (ключ, готовый контур бечёвки)
        self.pre = None                     # примерка цвета: курсор над мотком в меню
        self.hot_tab = 0.0
        self.hot_arrow = 0.0
        self.tab_w = None                   # ширина ярлычка, едет за текстом
        self.tab_tw = 0.0

    def color(self, a=255):
        if self.pre is not None:
            return pal(self.pre, a)
        if self.cfade > 0.0:
            k = self.cfade * self.cfade * (3.0 - 2.0 * self.cfade)
            a1, b1 = PALETTE[self.prev_ci % len(PALETTE)], PALETTE[self.ci % len(PALETTE)]
            c = QColor(*(int(b1[i] + (a1[i] - b1[i]) * k) for i in range(3)))
            c.setAlpha(max(0, min(255, int(a))))
            return c
        return pal(self.ci, a)

    def twine_color(self, hot=0.0):
        return tint(self.color(255), 255, TWINE_TINT + 0.12 * hot)

    def ui_color(self, a=255):
        """Тот же цвет, но светлее: для стрелок и меню на тёмном фоне, где приглушённый тон терялся бы."""
        c = self.color(255).lighter(130)
        c.setAlpha(max(0, min(255, int(a))))
        return c


class Ghost:
    """Расформированная группа: бечёвка втягивается в первую булавку, булавки одна за другой отрываются от доски."""
    def __init__(self, g):
        self.p = [list(q) for q in g.p]
        self.ps = list(g.ps)
        self.fr = pin_fracs(self.p)
        self.ci, self.name, self.cen, self.tab_w, self.t = g.ci, g.name, g.cen, g.tab_w, 0.0


class Flash:
    """Контур вокруг карточки: вошла в группу (сжимается на неё) или вышла (улетает от неё)."""
    def __init__(self, card, ci, kind):
        self.card, self.ci, self.kind, self.t = card, ci, kind, 0.0


class Item:
    def __init__(self, kind, angle, group=None, ci=0, born=None, width=0.0):
        self.kind, self.angle, self.group, self.ci, self.width = kind, angle, group, ci, width
        self.born = ((angle + 580) % 360) * 0.0007 if born is None else born     # вылетают волной по кругу
        self.hot = 0.0


class Popup:
    """Меню в стиле радиального: предметы вокруг булавки. Пока кнопка зажата (fresh) — выбор взмахом,
    когда меню просто висит — только прямым попаданием по предмету."""

    def __init__(self, center, origin, items=(), group=None, fresh=False):
        self.items, self.gone = list(items), []             # gone: ярлычки прошлой страницы, ещё тают
        self.center, self.origin, self.cursor = QPointF(center), QPointF(origin), QPointF(origin)
        self.tip = QPointF(center)
        self.group, self.fresh = group, fresh
        self.pool, self.page = [], 0                        # группы для «добавить» и номер страницы
        self.hover = None
        self.el = 0.0
        self.closing = False
        self.out = 0.0
        self.chosen = None

    def pos(self, it, dist=MENU_DIST):
        a = math.radians(it.angle)
        dx, dy = math.cos(a) * dist, math.sin(a) * dist
        if it.kind == "add":                                # ярлычки растут наружу и не лезут на предметы
            dx = max(dx, (30.0 + it.width / 2.0) * dist / MENU_DIST)
        return QPointF(self.center.x() + dx, self.center.y() + dy)

    def hit(self, p):
        if not self.fresh:
            for it in self.items:
                q = self.pos(it)
                dx, dy = p.x() - q.x(), p.y() - q.y()
                if (abs(dx) <= it.width / 2 + 6 and abs(dy) <= 20) if it.kind == "add" else math.hypot(dx, dy) <= 28:
                    return it
            return None
        dx, dy = p.x() - self.origin.x(), p.y() - self.origin.y()
        if math.hypot(dx, dy) <= 28:
            return None
        a = math.degrees(math.atan2(dy, dx))
        near = [(abs((a - it.angle + 540) % 360 - 180), i) for i, it in enumerate(self.items)]
        d, i = min(near)
        return self.items[i] if d < 28 else None


# --- предметы меню ---
_sprites = {}


def _spool(q, color):
    q.fillRect(QRectF(-14, -19, 28, 7), QColor("#c99a5b"))
    q.fillRect(QRectF(-11, -12, 22, 24), color)
    q.setPen(QPen(QColor(0, 0, 0, 68), 1.2))
    for y in range(-12, 8, 5):
        q.drawLine(QPointF(-11, y), QPointF(11, y + 4))
    q.fillRect(QRectF(-14, 12, 28, 7), QColor("#a87a40"))


def _stroke(q, a, b, color, w):
    q.setPen(QPen(QColor(color), w, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
    q.drawLine(QPointF(*a), QPointF(*b))


def _frame(q, left, top, w, h, color, gap=False):
    """Мини-группа, как на доске: рамка из бечёвки с булавками по углам. gap — разрыв в правой стороне."""
    right, bottom = left + w, top + h
    lines = [((left, top), (right, top)), ((left, top), (left, bottom)), ((left, bottom), (right, bottom))]
    if gap:
        lines += [((right, top), (right, top + 4)), ((right, bottom - 4), (right, bottom))]
    else:
        lines.append(((right, top), (right, bottom)))
    for a, b in lines:
        _stroke(q, a, b, color, 3.2)
    q.setPen(Qt.PenStyle.NoPen)
    q.setBrush(QColor("#c62828"))
    for x in (left, right):
        for y in (top, bottom):
            q.drawEllipse(QPointF(x, y), 3.0, 3.0)


def _draw_object(q, kind, ci, text):
    if kind == "add":                                       # бумажный ярлычок с полоской цвета группы
        f = hand_font(11)
        w = QFontMetrics(f).horizontalAdvance(text) + 34
        q.fillRect(QRectF(-w / 2, -14, w, 28), QColor("#efe4c0"))
        q.fillRect(QRectF(-w / 2, -14, 8, 28), pal(ci))
        q.setFont(f)
        q.setPen(QColor("#2b2418"))
        q.drawText(QRectF(-w / 2 + 8, -14, w - 8, 28), Qt.AlignmentFlag.AlignCenter, text)
    elif kind in ("color", "paint"):
        _spool(q, pal(ci))
    elif kind == "new":                                     # моток пеньки и стикер с плюсом
        _spool(q, QColor("#be9f6c"))
        q.fillRect(QRectF(5, 3, 17, 17), QColor("#f5e28c"))
        _stroke(q, (9, 11.5), (18, 11.5), "#5a4a20", 2.4)
        _stroke(q, (13.5, 7), (13.5, 16), "#5a4a20", 2.4)
    elif kind == "pull":                                    # карточка выезжает из рамки группы
        _frame(q, -21, -16, 24, 32, QColor("#d8bd84"), gap=True)
        q.fillRect(QRectF(-9, -9, 17, 18), QColor("#f6efd8"))
        for y in (-3, 3):
            _stroke(q, (-5, y), (4, y), "#6a5a3a", 1.6)
        for a, b in (((11, 0), (23, 0)), ((18, -6), (23, 0)), ((18, 6), (23, 0))):
            _stroke(q, a, b, "#ffffff", 3.2)
    elif kind == "cut":                                     # рамка группы летит в ведро
        _draw_menu_object(q, "trash", "")
        q.save()
        q.translate(3, -23)
        q.rotate(16)
        _frame(q, -11, -7, 22, 14, pal(ci))
        q.restore()
    elif kind == "more":                                    # стопка ярлычков
        for i, c in ((2, "#c9bb92"), (1, "#ddd0a8"), (0, "#efe4c0")):
            q.fillRect(QRectF(-19 + i * 4, -6 - i * 7, 34, 18), QColor(c))
        _stroke(q, (-12, 3), (9, 3), "#2b2418", 2)
    elif kind == "ren":
        _draw_menu_object(q, "rename", "")                  # тот же карандаш, что в меню доски


def _sprite(kind, ci, text, dpr):
    """Предмет с мягкой тенью на поле 190x70, рисуется один раз."""
    res = max(2.0, dpr * 1.5)
    key = (kind, ci, text, res)
    pm = _sprites.get(key)
    if pm is not None:
        return pm
    w, h = round(190 * res), round(70 * res)

    def blank():
        img = QImage(w, h, QImage.Format.Format_ARGB32_Premultiplied)
        img.fill(Qt.GlobalColor.transparent)
        return img

    art = blank()
    q = QPainter(art)
    q.setRenderHint(QPainter.RenderHint.Antialiasing)
    q.translate(w / 2, h / 2)
    q.scale(res, res)
    _draw_object(q, kind, ci, text)
    q.end()
    sil = art.copy()
    q = QPainter(sil)
    q.setCompositionMode(QPainter.CompositionMode.CompositionMode_SourceIn)
    q.fillRect(sil.rect(), QColor(0, 0, 0, 135))
    q.end()
    for sw, sh in ((round(w / res / 2.5), round(h / res / 2.5)), (w, h)):     # дешёвое размытие
        sil = sil.scaled(sw, sh, Qt.AspectRatioMode.IgnoreAspectRatio, Qt.TransformationMode.SmoothTransformation)
    out = blank()
    q = QPainter(out)
    q.drawImage(QPointF(2.3 * res, 3.5 * res), sil)
    q.drawImage(QPointF(0, 0), art)
    q.end()
    pm = _sprites[key] = QPixmap.fromImage(out)
    return pm


class Groups:
    def __init__(self, view):
        self.view = view
        self.groups = []
        self.ghosts = []
        self.flashes = []
        self.sel = []                       # выделенные карточки (пока открыто меню)
        self.sel_fade = None                # [карточки, t]: выделение тает после отмены
        self.band = None                    # рамка выделения в координатах окна
        self.popup = None
        self.leaving = []                   # закрывающиеся меню
        self._press = None                  # где нажали ЛКМ на пустом месте
        self._selecting = False
        self._swallow = False               # нажатие съели — отпускание тоже не отдаём доске
        self._tabs = []                     # [(QRectF, Group)] ярлычки, как нарисовали в последний раз
        self._arrows = []                   # [(QPointF, Group)] стрелки
        self._hover_arrow = None
        self._hover_tab = None
        self._arrive = None                 # к этой группе летит камера: по прилёте вспыхнет рамка
        self._uids = None                   # кэш: uid всех сгруппированных карточек
        self.ed_g = None                    # группа, чьё название сейчас вводят на ярлычке
        self.ed_text, self.ed_caret, self.ed_new, self.ed_t0 = "", 0, False, 0.0
        self._ed_geom = None                # (x начала текста на экране, масштаб ярлычка): чтобы клик ставил каретку
        self._clock = QElapsedTimer()
        self._clock.start()
        self._last = 0.0
        self._timer = QTimer(view)
        self._timer.setInterval(16)
        self._timer.timeout.connect(self._tick)
        view.guide_skip = self.is_grouped   # общая стрелка не целится в сгруппированные карточки
        sc = view.scene()
        self._under = hasattr(sc, "under")  # в board.py есть хук «под карточками»: бечёвка лежит на пробке
        if self._under:
            sc.under.append(self.paint_under)
        if not getattr(view, "_gl", False):
            sc.changed.connect(self._on_changed)

    # ------------------------------------------------------------------ данные
    def _scene(self):
        return self.view.scene()

    def _upd(self):
        self.view.viewport().update()

    def _now(self):
        return self._clock.elapsed() / 1000.0

    def _changed(self):
        self._uids = None
        self._scene().mark_dirty()
        self._kick()

    def is_grouped(self, card):
        if self._uids is None:
            self._uids = set().union(*(g.uids for g in self.groups)) if self.groups else set()
        return card.uid in self._uids

    def group_of(self, card):
        for g in self.groups:
            if card.uid in g.uids:
                return g
        return None

    def members(self, g):
        by = {c.uid: c for c in self._scene().cards if not c.dying}
        return [by[u] for u in g.uids if u in by]

    def _drop_group(self, g):
        """Убрать группу с доски; рамка уходит красиво."""
        if g in self.groups:
            self.groups.remove(g)
            if g is self.ed_g:
                self.ed_g = None
            self._uids = None
            if g.p is not None and g.tgt is not None:
                self.ghosts.append(Ghost(g))
            self._kick()

    def _prune(self):
        """Удалённые с доски карточки выходят из групп, пустые группы исчезают."""
        sc = self._scene()
        if not self.groups or sc.loading:
            return
        alive = {c.uid for c in sc.cards if not c.dying}
        changed = False
        for g in list(self.groups):
            gone = g.uids - alive
            if gone:
                g.uids -= gone
                self._shake(g)
                changed = True
                if not g.uids:
                    self._drop_group(g)
        if changed:
            self._uids = None
            sc.mark_dirty()

    @staticmethod
    def _card_rect(c):
        return c.mapToScene(QRectF(0, 0, c.w, c.h)).boundingRect()

    def _bbox(self, cards):
        box = QRectF()
        for c in cards:
            box = box.united(self._card_rect(c))
        return box.adjusted(-PAD_G, -PAD_G, PAD_G, PAD_G)

    def _next_color(self):
        used = {g.ci for g in self.groups}
        for i in range(len(PALETTE)):
            if i not in used:
                return i
        return len(self.groups) % len(PALETTE)

    @staticmethod
    def _shake(g, w=0.8):
        """Состав группы изменился: булавки поедут мягко, бечёвка задрожит."""
        g.glide = 0.7
        g.wob = max(g.wob, w)

    # ------------------------------------------------------------------ сохранение
    def save(self, data):
        self._end_edit(True)                                  # недописанное название тоже сохраняем
        data["groups"] = [{"name": g.name, "color": g.ci, "cards": sorted(g.uids)} for g in self.groups if g.uids]

    def load(self, data):
        quiet = getattr(self.view, "quiet_load", False)       # отмена действия: группы стоят на месте, без намотки
        old = {frozenset(g.uids): g for g in self.groups}
        self._reset_state()
        alive = {c.uid for c in self._scene().cards}
        raw = data.get("groups", [])
        for d in raw if isinstance(raw, list) else []:
            if not isinstance(d, dict):
                continue
            uids = {u for u in d.get("cards", []) if isinstance(u, str) and u in alive}
            if not uids:
                continue
            try:
                ci = int(d.get("color", 0)) % len(PALETTE)
            except (TypeError, ValueError):
                ci = 0
            self.groups.append(Group(str(d.get("name", ""))[:40] or "Группа", ci, uids, fresh=not quiet, hold=not quiet))
            was = old.get(frozenset(uids))
            if quiet and was is not None:                     # стрелка у края тоже не выскакивает заново
                g = self.groups[-1]
                g.arr, g.away, g.was_away = was.arr, was.away, was.was_away
        self._uids = None
        self._kick()

    def reset(self):
        self._reset_state()
        self._upd()

    def _reset_state(self):
        self.groups, self.ghosts, self.flashes, self.leaving = [], [], [], []
        self._uids = None
        self.sel, self.sel_fade = [], None
        self.band = None
        self.popup = None
        self.ed_g = None
        self._press = None
        self._selecting = False
        self._swallow = False
        self._arrive = None

    # ------------------------------------------------------------------ анимационный цикл
    def _ensure_timer(self):
        if not self._timer.isActive():
            self._last = self._now()
            self._timer.start()

    def _kick(self):
        self._ensure_timer()
        self._upd()

    def _busy(self):
        if self.ghosts or self.flashes or self.leaving or self.popup is not None or self.band is not None:
            return True
        if self.ed_g is not None:
            return True                                       # каретка мигает
        if self.sel_fade is not None or self._arrive is not None:
            return True
        for g in self.groups:
            if g.hold or g.want_edit:
                return True                                   # ждём, пока упадут карточки / домотается бечёвка
            if g.p is None or g.tgt is None:
                continue
            if (g.born < 1.0 or g.wob > 0.01 or g.glide > 0.0 or g.cfade > 0.0 or g.ping < 1.0
                    or g.arr != (1.0 if g.away else 0.0)
                    or any(a is not None and a < 1.0 for a in g.age)
                    or any(abs(g.ps[i] - g.vis[i]) > 0.01 for i in range(8))
                    or abs(g.hot_tab - (1.0 if g is self._hover_tab else 0.0)) > 0.01
                    or abs(g.hot_arrow - (1.0 if g is self._hover_arrow else 0.0)) > 0.01
                    or (g.tab_w is not None and abs(g.tab_w - g.tab_tw) > 0.3)
                    or any(abs(g.p[i][k] - g.tgt[i][k]) > 0.3 or abs(g.v[i][k]) > 0.5
                           for i in range(8) for k in range(2))):
                return True
        return False

    def _tick(self):
        now = self._now()
        dt = max(0.0, min(0.05, now - self._last))
        self._last = now
        self._step(dt)
        self._upd()
        if not self._busy():
            self._timer.stop()

    def _step(self, dt):
        def ex(rate):
            return 1.0 - math.exp(-rate * dt)

        if self._arrive is not None and getattr(self.view, "_fly", None) is None:
            if self._arrive in self.groups:                   # камера приехала: бечёвку дёргает
                self._arrive.wob = 1.0
            self._arrive = None
        for g in self.groups:
            if g.tgt is None or g.p is None:
                continue
            if g.drag:                                        # за рукой едем без отставания и перелёта
                w, z = 26.0, 1.0
            elif g.glide > 0.0:
                w, z = 9.0, 0.72
            else:
                w, z = 13.0, 0.8
            n = max(1, int(dt / (1 / 120.0)) + 1)
            h = dt / n
            spd = 0.0
            for i in range(8):
                for k in range(2):
                    x, v, t = g.p[i][k], g.v[i][k], g.tgt[i][k]
                    for _ in range(n):
                        v += (-w * w * (x - t) - 2.0 * z * w * v) * h
                        x += v * h
                    if abs(x - t) < 0.15 and abs(v) < 0.4:
                        x, v = t, 0.0
                    g.p[i][k], g.v[i][k] = x, v
                spd += math.hypot(g.v[i][0], g.v[i][1])
            g.glide = max(0.0, g.glide - dt)
            g.cfade = max(0.0, g.cfade - dt / 0.35)
            g.wt += dt * 19.0
            g.wob = max(0.0, g.wob - dt / 0.9)
            g.wob = max(g.wob, min(0.5, spd / 8.0 / 700.0))   # пока булавки едут, бечёвка играет
            for i in range(8):                                # лишние булавки втыкаются и выдёргиваются плавно
                g.ps[i] += (g.vis[i] - g.ps[i]) * ex(14.0)
                if abs(g.ps[i] - g.vis[i]) < 0.01:
                    g.ps[i] = g.vis[i]
            if g.born < 1.0:                                  # бечёвка едет от булавки к булавке; булавка втыкается, когда она рядом
                g.born_t += dt
                plan = wind_plan(g.p, g.vis)
                g.wind_total = plan[4]
                g.front, reached = wind_front(plan, g.born_t)
                for i in reached:
                    if g.age[i] is None:
                        g.age[i] = 0.0
                if g.born_t >= g.wind_total + TAIL:
                    g.born, g.front = 1.0, 1.0
                    for i in range(8):
                        if g.age[i] is None:                  # вершины, которые были лишними, — тоже на месте
                            g.age[i] = 0.0
                else:
                    g.born = min(0.999, g.born_t / (g.wind_total + TAIL))
            if g.want_edit and g.born >= 1.0:                 # ярлычок сел — можно вписывать название
                mode, g.want_edit = g.want_edit, None
                self._begin_edit(g, new=(mode == "new"))
            for i in range(8):
                if g.age[i] is not None and g.age[i] < 1.0:
                    g.age[i] = min(1.0, g.age[i] + dt / PIN_TIME)
            for attr, hovered in (("hot_tab", g is self._hover_tab), ("hot_arrow", g is self._hover_arrow)):
                cur, tgt = getattr(g, attr), (1.0 if hovered else 0.0)
                cur += (tgt - cur) * ex(18.0)
                setattr(g, attr, tgt if abs(cur - tgt) < 0.01 else cur)
            if g.away and not g.was_away:
                g.ping = 0.0                                  # стрелка появилась: кольцо-«пинг»
            g.was_away = g.away
            goal = 1.0 if g.away else 0.0
            g.arr = min(goal, g.arr + dt / 0.28) if g.arr < goal else max(goal, g.arr - dt / 0.18)
            if g.ping < 1.0:
                g.ping = min(1.0, g.ping + dt / 0.7)
            if g.tab_w is not None:
                g.tab_w += (g.tab_tw - g.tab_w) * ex(14.0)
                if abs(g.tab_w - g.tab_tw) < 0.3:
                    g.tab_w = g.tab_tw
        for gh in self.ghosts:
            gh.t += dt / GHOST_TIME
        self.ghosts = [gh for gh in self.ghosts if gh.t < 1.0]
        for f in self.flashes:
            f.t += dt / FLASH_TIME
        self.flashes = [f for f in self.flashes if f.t < 1.0 and f.card.scene() is not None]
        pop = self.popup
        if pop is not None:
            pop.el += dt
            for it in pop.items:
                it.hot += ((1.0 if it is pop.hover else 0.0) - it.hot) * ex(22.0)
            goal = pop.pos(pop.hover) if pop.hover is not None else pop.cursor
            pop.tip += (goal - pop.tip) * ex(22.0)
            pop.gone = [(it, t0) for it, t0 in pop.gone if pop.el - t0 < 0.14]
        for pop in self.leaving:
            pop.out += dt / MENU_CLOSE
        self.leaving = [pop for pop in self.leaving if pop.out < 1.0]
        if self.sel_fade is not None:
            self.sel_fade[1] += dt / 0.22
            if self.sel_fade[1] >= 1.0:
                self.sel_fade = None

    def _sync(self):
        """Куда должны встать булавки каждой группы и видна ли группа."""
        v = self.view
        vis = v.mapToScene(v.viewport().rect()).boundingRect()
        by = {c.uid: c for c in self._scene().cards if not c.dying}
        for g in self.groups:
            g.cards = [by[u] for u in g.uids if u in by]
            if not g.cards:
                g.tgt = None
                continue
            if g.hold:                                        # доска грузится: карточки ещё сыплются — бечёвку не показываем
                if any(getattr(c, "falling", False) for c in g.cards):
                    g.land_at = None
                    g.tgt = g.p = None
                    continue
                now = self._now()
                if g.land_at is None:
                    g.land_at = now
                if now - g.land_at < LAND_PAUSE:
                    g.tgt = g.p = None
                    continue
                g.hold = False
            pts = []
            for c in g.cards:                                 # настоящие углы карточек, с учётом поворота
                for x, y in ((0.0, 0.0), (c.w, 0.0), (c.w, c.h), (0.0, c.h)):
                    q = c.mapToScene(QPointF(x, y))
                    pts.append((q.x(), q.y()))
            g.tgt = dop_vertices(pts, PAD_G)
            g.vis = [0.0 if math.hypot(g.tgt[i][0] - g.tgt[i - 1][0], g.tgt[i][1] - g.tgt[i - 1][1]) < MERGE else 1.0
                     for i in range(8)]
            xs, ys = [q[0] for q in g.tgt], [q[1] for q in g.tgt]
            g.cen = ((min(xs) + max(xs)) / 2.0, (min(ys) + max(ys)) / 2.0)
            g.away = not any(vis.intersects(self._card_rect(c)) for c in g.cards)
            g.drag = any(c.dragging for c in g.cards)
            if g.p is None:
                g.p = [list(q) for q in g.tgt]
                g.v = [[0.0, 0.0] for _ in range(8)]
                g.ps = list(g.vis)

    def _on_changed(self, _rects):
        if self.groups and not getattr(self.view, "_gl", False):
            self._upd()                                       # в программном режиме вьюпорт обновляется кусками

    # ------------------------------------------------------------------ события доски
    def mouse_press(self, e):
        if self.ed_g is not None:
            if e.button() == Qt.MouseButton.LeftButton and self._tab_at(e.position()) is self.ed_g:
                self._ed_click(e.position())                  # клик в свой ярлычок — каретка в это место
                self._swallow = True
                return True
            self._end_edit(True)                              # клик мимо — ввод закончен, клик идёт дальше
        if e.button() != Qt.MouseButton.LeftButton:
            if self.popup is not None:                       # колёсико откроет меню доски — наше убираем
                self._close_popup()
            return False
        pos = e.position()
        self._press, self._selecting = None, False
        if self.popup is not None:
            it = self.popup.hit(pos)
            if it is not None:
                self._swallow = True
                self._popup_choose(it)
                return True
            self._close_popup()                              # щёлкнули мимо — меню закрылось, клик идёт дальше
        a = self._arrow_at(pos)
        if a is not None:
            self._swallow = True
            self._fly_to(a)
            return True
        t = self._tab_at(pos)
        if t is not None:
            self._swallow = True
            self._open_group_popup(t, pos)
            return True
        v = self.view
        if v.menu is not None or v.drawer.shown() or v.drawer.captures(pos):
            return False
        for it in v.items(pos.toPoint()):
            if isinstance(it, Card) and not it.dying:
                return False                                 # нажали на карточку — таскать, не выделять
        if self._scene().refresh_clip_hover(v.mapToScene(pos.toPoint())) is not None:
            return False                                     # клик по силуэту скрепки
        self._press = QPointF(pos)
        return False

    def mouse_move(self, e):
        pos = e.position()
        if self._press is not None:
            if not (e.buttons() & Qt.MouseButton.LeftButton):
                self._press, self._selecting = None, False
            else:
                if not self._selecting and math.hypot(pos.x() - self._press.x(), pos.y() - self._press.y()) > DRAG_MIN:
                    self._selecting = True
                if self._selecting:
                    self.band = QRectF(self._press, pos).normalized()
                    self._kick()
                    return True
        pop = self.popup
        if pop is not None:
            pop.cursor = QPointF(pos)
            h = pop.hit(pos)
            if h is not pop.hover:
                pop.hover = h
                if pop.group is not None:                    # примеряем цвет прямо на бечёвке
                    pop.group.pre = h.ci if h is not None and h.kind == "color" else None
                self._kick()
            if pop.fresh:
                return True
        ha = self._arrow_at(pos)
        ht = self._tab_at(pos)
        changed = False
        if ha is not self._hover_arrow or ht is not self._hover_tab:
            self._hover_arrow, self._hover_tab = ha, ht
            changed = True
        if changed:
            self._kick()
        return False

    def mouse_release(self, e):
        if e.button() != Qt.MouseButton.LeftButton:
            return False
        swallow, self._swallow = self._swallow, False
        pop = self.popup
        if pop is not None and pop.fresh:                    # отпустили после взмаха — выбор; нет — меню висит
            it = pop.hit(e.position())
            pop.fresh = False
            if it is not None:
                self._popup_choose(it)
        was, self._selecting, self._press = self._selecting, False, None
        band, self.band = self.band, None
        if was and band is not None:
            self._finish_selection(band, e.position())
            return True
        if band is not None:
            self._upd()
        return swallow

    def wheel(self, e):
        if self.popup is not None:
            self._close_popup()
        return False

    def escape(self):
        """Esc (его перехватывает горячая клавиша окна, а не keyPressEvent): отмена ввода названия, закрытие меню."""
        if self.ed_g is not None:
            self._end_edit(False)
            return True
        if self.popup is not None or self.band is not None:
            self._close_popup()
            self.band, self._selecting, self._press = None, False, None
            self._kick()
            return True
        return False

    def key_press(self, e):
        if self.ed_g is not None:
            self._edit_key(e)                                 # печатаем название; остальные клавиши доске не отдаём
            return True
        if e.key() == Qt.Key.Key_Escape and (self.popup is not None or self.band is not None):
            self._close_popup()
            self.band, self._selecting, self._press = None, False, None
            self._kick()
            return True
        return False

    def leave(self):
        if self._hover_arrow is not None or self._hover_tab is not None:
            self._hover_arrow = self._hover_tab = None
            self._kick()

    def resize(self):
        pass

    # ------------------------------------------------------------------ выделение и меню
    def _finish_selection(self, band, pos):
        v = self.view
        area = v.mapToScene(band.toRect()).boundingRect()
        sel = [c for c in self._scene().cards
               if c.isVisible() and not c.dying and area.intersects(self._card_rect(c))]
        if not sel:
            self._kick()
            return
        sel_uids = {c.uid for c in sel}
        area = self._bbox(sel).center()

        def far(g):
            cards = self.members(g)
            if not cards:
                return 1e18
            d = self._bbox(cards).center() - area
            return math.hypot(d.x(), d.y())

        pool = sorted((g for g in self.groups if not sel_uids <= g.uids), key=far)
        maxw = max((self._tag(g)[1] for g in pool), default=0)
        items = [Item("new", 180)]
        if len(pool) > 3:
            items.append(Item("more", 270))
        if any(self.is_grouped(c) for c in sel):
            items.append(Item("pull", 90))
        pop = Popup(self._clamp(pos, max(118.0, 34.0 + maxw * 1.1)), pos, items)
        pop.pool = pool
        self._fill_page(pop)
        self.sel = sel
        self._show_popup(pop)

    def _tag(self, g):
        fm = QFontMetrics(self._tab_font())
        text = fm.elidedText(g.name, Qt.TextElideMode.ElideRight, 130)
        return text, fm.horizontalAdvance(text) + 34

    def _fill_page(self, pop, again=False):
        """Ставит ярлычки текущей страницы. Остальные предметы меню не трогаются."""
        pop.gone += [(it, pop.el) for it in pop.items if it.kind == "add"]
        pop.items = [it for it in pop.items if it.kind != "add"]
        for i, g in enumerate(pop.pool[pop.page * 3:pop.page * 3 + 3]):
            pop.items.append(Item("add", (-40, 0, 40)[i], g, g.ci, pop.el + i * 0.04 if again else None, self._tag(g)[1]))

    def _clamp(self, pos, right=118.0):
        r = self.view.viewport().rect()
        return QPointF(max(118.0, min(r.width() - right, pos.x())), max(118.0, min(r.height() - 118.0, pos.y())))

    def _open_group_popup(self, g, pos):
        self.sel = []
        items = [Item("paint", 0, g, g.ci), Item("ren", 180, g), Item("cut", 90, g, g.ci)]
        self._show_popup(Popup(self._clamp(pos), pos, items, g, fresh=True))

    def _show_popup(self, pop):
        self.popup = pop
        self._kick()

    def _close_popup(self, chosen=None, keep_sel=False):
        pop = self.popup
        if pop is not None:
            if pop.group is not None:
                pop.group.pre = None
            pop.closing, pop.chosen = True, chosen
            self.leaving.append(pop)
            self.popup = None
        if self.sel and not keep_sel:
            self.sel_fade = [list(self.sel), 0.0]
            self.sel = []
        self._kick()

    def _popup_choose(self, it):
        pop = self.popup
        if it.kind == "more":                                # листаем: меню на месте, меняются только ярлычки
            pop.page = (pop.page + 1) % ((len(pop.pool) + 2) // 3)
            self._fill_page(pop, again=True)
            self._kick()
            return
        sel, grp = list(self.sel), pop.group
        self._close_popup(chosen=it, keep_sel=True)
        self.sel = []                                        # у выбранного действия своя анимация, выделение гасим
        if it.kind == "new":
            QTimer.singleShot(0, lambda: self._new_group(sel))   # диалог — уже после обработки мыши
        elif it.kind == "add":
            self._move_cards(sel, it.group)
        elif it.kind == "pull":
            self._move_cards(sel, None)
        elif it.kind == "ren":
            QTimer.singleShot(0, lambda: self._rename(grp))
        elif it.kind == "paint":                             # на том же месте раскладываются мотки
            items = [Item("color", i * 45 - 90, grp, i) for i in range(len(PALETTE))]
            self._show_popup(Popup(pop.center, pop.center, items, grp))
        elif it.kind == "color":
            self._set_color(grp, it.ci)
        elif it.kind == "cut":
            self._disband(grp)

    # ------------------------------------------------------------------ действия
    def _flash(self, card, ci, kind):
        self.flashes.append(Flash(card, ci, kind))

    def _default_name(self):
        taken = {g.name for g in self.groups}
        n = len(self.groups) + 1
        while f"Группа {n}" in taken:
            n += 1
        return f"Группа {n}"

    def _new_group(self, sel):
        cards = [c for c in sel if c.scene() is not None and not c.dying]
        uids = {c.uid for c in cards}
        if not uids:
            return
        for g in list(self.groups):
            if g.uids & uids:
                g.uids -= uids                               # карточка состоит только в одной группе
                self._shake(g)
                if not g.uids:
                    self._drop_group(g)
        g = Group(self._default_name(), self._next_color(), uids, fresh=True)
        g.want_edit = "new"                                  # бечёвка домотается — и на ярлычке можно сразу писать название
        self.groups.append(g)
        for c in cards:
            self._flash(c, g.ci, "add")
        self._changed()

    def _move_cards(self, cards, target):
        olds = {c.uid: self.group_of(c) for c in cards}
        uids = {c.uid for c in cards}
        for g in self.groups:
            if g.uids & uids:
                self._shake(g)                               # состав изменился: булавки поедут мягко
        for g in self.groups:
            g.uids -= uids
        if target is not None and target in self.groups:
            target.uids |= uids
            self._shake(target)
        for c in cards:
            old = olds[c.uid]
            if target is not None and old is not target:
                self._flash(c, target.ci, "add")
            elif target is None and old is not None:
                self._flash(c, old.ci, "remove")
        for g in list(self.groups):
            if not g.uids:
                self._drop_group(g)
        self._changed()

    def _rename(self, g):
        if g not in self.groups:
            return
        if g.born < 1.0:
            g.want_edit = g.want_edit or "rename"            # ярлычок ещё не сел — начнём, как сядет
        else:
            self._begin_edit(g, new=False)

    # --- ввод названия прямо на ярлычке (как на записках: каретка, стрелки, вставка) ---
    def _begin_edit(self, g, new=False):
        if g not in self.groups:
            return
        sc = self._scene()
        if getattr(sc, "editing", None) is not None:
            sc.end_edit()                                    # заканчиваем ввод в карточке — клавиатура теперь у ярлычка
        self._end_edit(True)                                 # другое название дописывали — закрепляем
        self._close_popup()
        self.ed_g, self.ed_new = g, new
        self.ed_text = "" if new else g.name
        self.ed_caret = len(self.ed_text)
        self.ed_t0 = self._now()
        self.view.setFocus()                                 # клавиатура должна идти во вьюху, а не в строку поиска
        self._kick()

    def _end_edit(self, commit):
        g = self.ed_g
        if g is None:
            return
        self.ed_g = None
        self._ed_geom = None
        name = " ".join(self.ed_text.split())[:NAME_MAX]
        if commit and g in self.groups and name and name != g.name:
            g.name = name
            g.wob = max(g.wob, 0.7)
            self._changed()
        self._kick()

    def _touch_ed(self):
        self.ed_t0 = self._now()                             # каретка не мигает, пока печатаешь
        self._kick()

    def _edit_key(self, e):
        K = Qt.Key
        key, mods = e.key(), e.modifiers()
        ctrl = bool(mods & (Qt.KeyboardModifier.ControlModifier | Qt.KeyboardModifier.MetaModifier))
        t, c = self.ed_text, self.ed_caret
        new = None
        if key in (K.Key_Return, K.Key_Enter):
            self._end_edit(True)
            return
        if key == K.Key_Escape:
            self._end_edit(False)
            return
        if key == K.Key_Left:
            self.ed_caret = max(0, c - 1)
        elif key == K.Key_Right:
            self.ed_caret = min(len(t), c + 1)
        elif key == K.Key_Home:
            self.ed_caret = 0
        elif key == K.Key_End:
            self.ed_caret = len(t)
        elif key == K.Key_Backspace:
            if c > 0:
                new = (t[:c - 1] + t[c:], c - 1)
        elif key == K.Key_Delete:
            if c < len(t):
                new = (t[:c] + t[c + 1:], c)
        elif e.matches(QKeySequence.StandardKey.Paste):
            s = " ".join(clipboard_text().split())          # переводы строк — в пробелы
            s = "".join(ch for ch in s if ch.isprintable())
            if s:
                new = (t[:c] + s + t[c:], c + len(s))
        elif e.matches(QKeySequence.StandardKey.Copy):
            QGuiApplication.clipboard().setText(t)
        else:
            s = e.text()
            if s and not ctrl and s.isprintable():
                new = (t[:c] + s + t[c:], c + len(s))
        if new is not None:
            text = new[0][:NAME_MAX]
            self.ed_text, self.ed_caret = text, min(new[1], len(text))
        self._touch_ed()

    def _ed_click(self, pos):
        """Клик в ярлычок во время ввода: каретка встаёт между ближайшими буквами."""
        if self._ed_geom is None or not self.ed_text:
            return
        x0, ts = self._ed_geom
        fm = QFontMetrics(self._tab_font())
        rel = (pos.x() - x0) / ts
        best = len(self.ed_text)
        for i in range(len(self.ed_text)):
            a, b = fm.horizontalAdvance(self.ed_text[:i]), fm.horizontalAdvance(self.ed_text[:i + 1])
            if rel < (a + b) / 2.0:
                best = i
                break
        self.ed_caret = best
        self._touch_ed()

    def _set_color(self, g, ci):
        if g in self.groups and g.ci != ci:
            g.ci, g.cfade = ci, 0.0                          # цвет уже примерен под курсором — без перелива
            g.wob = max(g.wob, 0.7)
            self._changed()

    def _disband(self, g):
        if g in self.groups:
            for c in self.members(g):
                self._flash(c, g.ci, "remove")
            self._drop_group(g)
            self._changed()

    def _fly_to(self, g):
        cards = self.members(g)
        if not cards:
            return
        v = self.view
        box = self._bbox(cards)
        r = v.viewport().rect()
        fit = min(r.width() / max(box.width(), 1.0), r.height() / max(box.height(), 1.0)) * 0.92
        cur = v.transform().m11()
        z = max(cur, min(1.0, fit)) if fit >= cur else fit     # не влезает — подбираем зум, влезает — не отдаляем камеру
        g.ping = 0.0                                          # отклик на клик
        self._arrive = g
        v.fly_to(box.center(), max(0.25, min(3.0, z)))
        self._kick()

    # ------------------------------------------------------------------ рисование
    def paint(self, p, r):
        if not self._under:
            self._prune()
            self._sync()
        v = self.view
        vt = v.viewportTransform()
        r = v.viewport().rect()
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        now = self._now()
        if not self._under:                                   # в board.py нет хука «под карточками»: бечёвка рисуется тут, поверх всего
            p.save()
            p.setTransform(vt)
            self.paint_under(p, v.mapToScene(r).boundingRect())
            p.restore()
        self._paint_arrows(p, r)
        self._paint_flashes(p, vt)
        self._paint_selection(p, vt, now)
        if self.band is not None:
            pen = QPen(QColor(255, 214, 140, 215), 1.2, Qt.PenStyle.DashLine)
            pen.setDashOffset(-now * 14.0)                    # бегущие муравьи
            p.setPen(pen)
            p.setBrush(QColor(255, 214, 140, 26))
            p.drawRect(self.band)
        for pop in self.leaving:
            self._paint_popup(p, pop, r)
        if self.popup is not None:
            self._paint_popup(p, self.popup, r)
        if self._busy():
            self._ensure_timer()                              # что-то ещё движется (булавки догоняют карточки) — таймер должен идти

    def paint_tabs(self, p, r):
        """Ярлычки: рисуются до ящика и блокнота, чтобы те их перекрывали."""
        if not self._under:
            self._prune()
            self._sync()
        vt = self.view.viewportTransform()
        area = QRectF(self.view.viewport().rect())
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        self._tabs = []
        for gh in self.ghosts:
            self._paint_ghost_tab(p, vt, gh, area)
        for g in self.groups:
            if g.p is not None and g.tgt is not None:
                self._paint_tab_of(p, vt, g, area)

    def _tab_font(self):
        return hand_font(11)                                  # тот же «рукописный» шрифт, что и на записках

    def _paint_tape(self, p, tab, color, text, font, al, hot=0.0, caret=None, faint=False):
        """Ярлычок: полоска малярного скотча цвета группы, надпись от руки; чуть наклонён, как наклеили на глаз."""
        mix = 0.55 + 0.1 * hot
        tape = QColor(int(color.red() * mix + PAPER[0] * (1 - mix)), int(color.green() * mix + PAPER[1] * (1 - mix)),
                      int(color.blue() * mix + PAPER[2] * (1 - mix)), int(238 * al))
        p.save()
        c = tab.center()
        p.translate(c)
        p.rotate(-1.3)
        p.translate(-c.x(), -c.y())
        path = tape_path(tab)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(0, 0, 0, int(55 * al)))
        p.drawPath(path.translated(1.0, 2.0))
        p.setBrush(tape)
        p.drawPath(path)
        p.setPen(QPen(QColor(255, 255, 255, int(70 * al)), 1.0))      # блик и тень по краям полоски
        p.drawLine(QPointF(tab.left() + 1, tab.top() + 1.5), QPointF(tab.right() - 1, tab.top() + 1.5))
        p.setPen(QPen(QColor(60, 40, 20, int(34 * al)), 1.0))
        p.drawLine(QPointF(tab.left() + 1, tab.bottom() - 1.5), QPointF(tab.right() - 1, tab.bottom() - 1.5))
        p.setClipRect(tab)
        p.setFont(font)
        p.setPen(QColor(38, 30, 24, int((110 if faint else 255) * al)))      # faint — подсказка «Название…» в пустом ярлычке
        p.drawText(tab, Qt.AlignmentFlag.AlignCenter, text)
        if caret is not None and caret[1]:                                   # caret = (сдвиг от начала текста, мигает ли сейчас)
            x = c.x() - QFontMetrics(font).horizontalAdvance(text) / 2.0 + caret[0]
            p.setPen(QPen(QColor(38, 30, 24, int(235 * al)), 1.4))
            p.drawLine(QPointF(x, c.y() - 8.0), QPointF(x, c.y() + 8.0))
        p.restore()

    def paint_under(self, p, rect):
        """Бечёвка и булавки — на пробке, под карточками и нитками. Painter в координатах сцены (зовёт Board.drawBackground)."""
        if not self.groups and not self.ghosts:
            return
        self._prune()
        self._sync()
        p.save()
        try:
            p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
            for gh in self.ghosts:
                self._paint_ghost_twine(p, gh, rect)
            for g in self.groups:
                if g.p is not None and g.tgt is not None:
                    self._paint_twine(p, g, rect)
        finally:
            p.restore()
        if self._busy():
            self._ensure_timer()

    @staticmethod
    def _draw_rope(p, path, col, wk=1.0):
        """Витая бечёвка: тень тем же сдвигом, что у ниток, тёмная основа, светлая прядь и частые тёмные поперечные штрихи."""
        w = TWINE_W * wk
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(QColor(0, 0, 0, 62), w, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.drawPath(path.translated(3.0, 5.0))
        dark = col.lighter(190) if col.lightness() < 70 else col.darker(165)     # на чёрной витки светлые
        p.setPen(QPen(dark, w, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.drawPath(path)
        p.setPen(QPen(col, w * 0.62, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.drawPath(path)
        twist = QPen(dark, w * 0.62)
        twist.setDashPattern([0.45, 1.35])
        twist.setCapStyle(Qt.PenCapStyle.FlatCap)
        if p.transform().m11() >= 0.55:                  # на отдалении витки не видны, а пунктир дорогой
            p.setPen(twist)
            p.drawPath(path)

    @staticmethod
    def _draw_pin(p, x, y, col, ps, age, hot=0.0):
        """Булавка с шляпкой цвета группы. age 0 -> 1: занесена над доской и втыкается (с лёгким «вдавливанием»);
        ps < 1: булавка выдёргивается / ещё не нужна — поднимается над доской и тает."""
        rise = max(-0.12, 1.0 - ease_back(age)) + (1.0 - ps)
        a = min(1.0, age * 4.0) * min(1.0, ps * 1.6)
        if a <= 0.01:
            return
        r = PIN_R * (1.0 + 0.7 * rise) * (1.0 + 0.08 * hot)
        p.setPen(Qt.PenStyle.NoPen)
        if hot > 0.02:
            glow = col.lighter(150)
            glow.setAlpha(int(70 * hot * a))
            p.setBrush(glow)
            p.drawEllipse(QPointF(x, y), r + 5.0, r + 5.0)
        p.setBrush(QColor(0, 0, 0, int(85 * a * max(0.4, 1.0 - 0.4 * rise))))
        p.drawEllipse(QPointF(x + 2.0 + 7.0 * rise, y + 3.0 + 10.0 * rise), r, r)
        gr = QRadialGradient(QPointF(x - 2.0, y - 2.0), r * 1.35)
        for stop, c in ((0.0, col.lighter(170)), (0.45, col), (1.0, col.darker(240))):
            c = QColor(c)
            c.setAlpha(int(255 * a))
            gr.setColorAt(stop, c)
        p.setBrush(gr)
        p.drawEllipse(QPointF(x, y), r, r)

    def _paint_twine(self, p, g, rect):
        xs, ys = [q[0] for q in g.p], [q[1] for q in g.p]
        if not QRectF(min(xs), min(ys), max(xs) - min(xs), max(ys) - min(ys)).adjusted(-40, -40, 40, 40).intersects(rect):
            return
        hot = g.hot_tab
        front = g.front if g.born < 1.0 else 1.0
        key = (tuple(map(tuple, g.p)), g.cen, g.wob, g.wt, front)
        if g.rope is None or g.rope[0] != key:
            g.rope = (key, path_upto(twine_polyline(g.p, g.cen, g.wob, g.wt), front))
        path = g.rope[1]
        self._draw_rope(p, path, g.twine_color(hot), 1.0 + 0.15 * hot)
        col = g.color()
        for i in range(8):
            if g.age[i] is not None and g.ps[i] > 0.02:
                self._draw_pin(p, g.p[i][0], g.p[i][1], col, g.ps[i], g.age[i], hot)

    def _paint_ghost_twine(self, p, gh, rect):
        xs, ys = [q[0] for q in gh.p], [q[1] for q in gh.p]
        if not QRectF(min(xs), min(ys), max(xs) - min(xs), max(ys) - min(ys)).adjusted(-40, -40, 40, 40).intersects(rect):
            return
        e = smooth(gh.t)
        poly = twine_polyline(gh.p, gh.cen, 0.4 * (1.0 - e), gh.t * 30.0)
        self._draw_rope(p, path_upto(poly, 1.0 - e), tint(pal(gh.ci)))
        col = pal(gh.ci)
        for i in range(8):
            if gh.ps[i] > 0.02:
                u = max(0.0, min(1.0, (e - (1.0 - gh.fr[i]) * 0.8) / 0.2))      # булавка отрывается, когда бечёвка с неё уползла
                self._draw_pin(p, gh.p[i][0], gh.p[i][1], col, gh.ps[i] * (1.0 - u), 1.0)

    # --- ярлычок: полоска скотча на бечёвке, у левого края верхней стороны; размер идёт за зумом доски ---
    def _tab_scale(self):
        return max(0.6, min(1.5, self.view.transform().m11()))

    def _draw_tab(self, p, vt, P, width, text, font, color, al, hot, view_rect, g=None, lift_extra=0.0):
        ts = self._tab_scale()
        a = vt.map(QPointF(P[5][0], P[5][1]))
        lift = (1.0 - ease_out(al)) * 9.0 + lift_extra
        ax, ay = a.x(), a.y()
        hit = QRectF(ax + 12.0 * ts, ay + (-12.0 - lift) * ts, width * ts, 24.0 * ts)
        if not hit.intersects(view_rect):
            return
        dim = 1.0 - 0.5 * getattr(self._scene(), "focus_e", 0.0)             # в режиме фокуса доска темнеет — ярлычок тоже
        caret, faint = None, False
        if g is not None and g is self.ed_g:                                 # на этом ярлычке сейчас печатают
            fm = QFontMetrics(font)
            faint = not self.ed_text
            on = int((self._now() - self.ed_t0) * 1.9) % 2 == 0
            caret = (0.0 if faint else float(fm.horizontalAdvance(self.ed_text[:self.ed_caret])), on)
            self._ed_geom = (ax + ts * (12.0 + width / 2.0 - fm.horizontalAdvance(text) / 2.0), ts)
        p.save()
        p.translate(ax, ay)
        p.scale(ts, ts)
        self._paint_tape(p, QRectF(12.0, -12.0 - lift, width, 24.0), color, text, font, al * dim, hot, caret, faint)
        p.restore()
        if g is not None:
            self._tabs.append((hit, g))

    def _paint_tab_of(self, p, vt, g, view_rect):
        al = max(0.0, min(1.0, (g.born_t - g.wind_total) / TAIL)) if g.born < 1.0 else 1.0     # ярлычок садится, когда бечёвка замкнулась
        if al <= 0.0:
            return
        f = self._tab_font()
        fm = QFontMetrics(f)
        if g is self.ed_g:                                                   # название вводят прямо тут: без обрезки, пустой — с подсказкой
            text = self.ed_text or "Название…"
            g.tab_tw = float(max(fm.horizontalAdvance(text) + 26, 96))
        else:
            text = fm.elidedText(g.name, Qt.TextElideMode.ElideRight, 200)
            g.tab_tw = float(fm.horizontalAdvance(text) + 26)
        if g.tab_w is None:
            g.tab_w = g.tab_tw
        self._draw_tab(p, vt, g.p, g.tab_w, text, f, g.color(), al, g.hot_tab, view_rect, g)

    def _paint_ghost_tab(self, p, vt, gh, view_rect):
        f = self._tab_font()
        fm = QFontMetrics(f)
        text = fm.elidedText(gh.name, Qt.TextElideMode.ElideRight, 200)
        w = gh.tab_w if gh.tab_w is not None else float(fm.horizontalAdvance(text) + 26)
        e = ease_out(gh.t)
        self._draw_tab(p, vt, gh.p, w, text, f, pal(gh.ci), 1.0 - e, 0.0, view_rect, None, e * 14.0)

    def _tab_at(self, pos):
        drawer = self.view.drawer
        if drawer.shown() and drawer.captures(pos):      # ярлычок под ящиком не нажимается
            return None
        for rect, g in self._tabs:
            if rect.contains(pos):
                return g
        return None

    # --- стрелки: у каждой группы свои, цвет группы; стоят вдоль края окна и не налезают друг на друга ---
    @staticmethod
    def _perim(pt, c, hx, hy):
        """Точка на рамке (центр c, полуразмеры hx, hy) -> расстояние вдоль неё по часовой от левого верхнего угла."""
        x, y = pt.x() - c.x(), pt.y() - c.y()
        w, h = 2 * hx, 2 * hy
        if abs(x) / hx >= abs(y) / hy:
            return (w + (y + hy)) if x > 0 else (2 * w + h + (hy - y))
        return (x + hx) if y < 0 else (w + h + (hx - x))

    @staticmethod
    def _perim_pt(s, c, hx, hy):
        w, h = 2 * hx, 2 * hy
        s %= 2 * (w + h)
        if s < w:
            return QPointF(c.x() - hx + s, c.y() - hy)
        if s < w + h:
            return QPointF(c.x() + hx, c.y() - hy + (s - w))
        if s < 2 * w + h:
            return QPointF(c.x() + hx - (s - w - h), c.y() + hy)
        return QPointF(c.x() - hx, c.y() + hy - (s - 2 * w - h))

    def _paint_arrows(self, p, r):
        self._arrows = []
        shown = [g for g in self.groups if g.arr > 0.01 and g.tgt is not None]
        if not shown:
            return
        c = QPointF(r.width() / 2.0, r.height() / 2.0)
        hx, hy = max(1.0, r.width() / 2 - ARROW_MARGIN), max(1.0, r.height() / 2 - ARROW_MARGIN)
        c0 = self.view.mapToScene(r).boundingRect().center()
        spots = []
        for g in shown:
            vx, vy = g.cen[0] - c0.x(), g.cen[1] - c0.y()
            d = math.hypot(vx, vy) or 1.0
            ux, uy = vx / d, vy / d
            t = min(hx / abs(ux) if ux else 1e30, hy / abs(uy) if uy else 1e30)
            pt = QPointF(c.x() + ux * t, c.y() + uy * t)
            spots.append([self._perim(pt, c, hx, hy), g, ux, uy])
        spots.sort(key=lambda s: s[0])
        for i in range(1, len(spots)):                       # раздвигаем стрелки, которые встали рядом
            spots[i][0] = max(spots[i][0], spots[i - 1][0] + ARROW_GAP)
        for s, g, ux, uy in spots:
            pt = self._perim_pt(s, c, hx, hy)
            if g.arr > 0.5:
                self._arrows.append((pt, g))
            self._paint_arrow(p, pt, g, ux, uy, r)

    def _paint_arrow(self, p, pt, g, ux, uy, r):
        hot = g.hot_arrow
        al = min(1.0, g.arr * 2.0)
        sc = ease_back(g.arr)                                 # выскакивает с отскоком, при уходе сжимается
        p.save()
        p.translate(pt)
        if g.ping < 1.0:                                      # кольцо-«пинг»
            e = ease_out(g.ping)
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.setPen(QPen(g.ui_color(int(170 * (1.0 - g.ping))), 2.0))
            p.drawEllipse(QPointF(0, 0), ARROW_R + 26 * e, ARROW_R + 26 * e)
        p.scale(sc * (1.0 + 0.08 * hot), sc * (1.0 + 0.08 * hot))
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(0, 0, 0, int(70 * al)))
        p.drawEllipse(QPointF(1.5, 2.5), ARROW_R, ARROW_R)
        p.setBrush(QColor(28 + int(14 * hot), 22 + int(10 * hot), 16, int((215 + 20 * hot) * al)))
        p.setPen(QPen(g.ui_color(int((225 + 30 * hot) * al)), 1.8 + 0.7 * hot))
        p.drawEllipse(QPointF(0, 0), ARROW_R, ARROW_R)
        p.rotate(math.degrees(math.atan2(uy, ux)))
        arrow = QPainterPath(QPointF(10, 0))
        for q in ((-5, -8), (-2, 0), (-5, 8)):
            arrow.lineTo(QPointF(*q))
        arrow.closeSubpath()
        p.setPen(QPen(g.ui_color(int(255 * al)), 1.2, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.setBrush(g.ui_color(int(255 * al)))
        p.drawPath(arrow)
        p.restore()
        if hot > 0.02:                                        # название группы рядом со стрелкой, внутрь окна
            f = self._tab_font()
            fm = QFontMetrics(f)
            text = fm.elidedText(g.name, Qt.TextElideMode.ElideRight, 200)
            w = fm.horizontalAdvance(text) + 18
            slide = (1.0 - ease_out(hot)) * 10.0              # выезжает от стрелки
            cx = pt.x() - ux * (ARROW_R + 8 + abs(ux) * w / 2 - slide)
            cy = pt.y() - uy * (ARROW_R + 8 + abs(uy) * 11 - slide)
            box = QRectF(cx - w / 2, cy - 11, w, 22)
            box.moveLeft(max(4.0, min(r.width() - w - 4.0, box.left())))
            box.moveTop(max(4.0, min(r.height() - 26.0, box.top())))
            p.save()
            p.setOpacity(min(1.0, hot * 1.4))
            p.setPen(QPen(g.ui_color(), 1.2))
            p.setBrush(QColor(28, 22, 16, 230))
            p.drawRoundedRect(box, 7, 7)
            p.setFont(f)
            p.setPen(QColor(245, 236, 214))
            p.drawText(box, Qt.AlignmentFlag.AlignCenter, text)
            p.restore()

    def _arrow_at(self, pos):
        for pt, g in self._arrows:
            if math.hypot(pos.x() - pt.x(), pos.y() - pt.y()) <= ARROW_R + 2:
                return g
        return None

    # --- вспышки карточек и подсветка выделенного ---
    def _paint_flashes(self, p, vt):
        for f in self.flashes:
            c = f.card
            if c.scene() is None:
                continue
            if f.kind == "add":                               # контур сжимается на карточку и гаснет
                grow, a = (1.0 - ease_out(f.t * 1.4)) * 16.0, 1.0 - f.t
                fill = int(34 * a)
            else:                                             # контур улетает от карточки
                grow, a = ease_out(f.t) * 22.0, 1.0 - f.t
                fill = 0
            poly = vt.map(QPolygonF(c.mapToScene(QRectF(-2 - grow, -2 - grow, c.w + 4 + 2 * grow, c.h + 4 + 2 * grow))))
            p.setBrush(pal(f.ci, fill))
            p.setPen(QPen(pal(f.ci, 230 * a), 2.4))
            p.drawPolygon(poly)

    def _paint_selection(self, p, vt, now):
        fade = 1.0
        if self.band is not None:                            # пока обводят — подсвечиваем, что попадёт
            area = self.view.mapToScene(self.band.toRect()).boundingRect()
            cards = [c for c in self._scene().cards
                     if c.isVisible() and not c.dying and area.intersects(self._card_rect(c))]
        elif self.sel:
            cards = [c for c in self.sel if c.scene() is not None]
        elif self.sel_fade is not None:
            cards = [c for c in self.sel_fade[0] if c.scene() is not None]
            fade = 1.0 - ease_out(self.sel_fade[1])
        else:
            return
        if not cards:
            return
        pulse = 0.5 + 0.5 * math.sin(now * 5.0)               # выделение мягко дышит
        p.setBrush(QColor(255, 214, 140, int((16 + 14 * pulse) * fade)))
        p.setPen(QPen(QColor(255, 224, 170, int((170 + 70 * pulse) * fade)), 1.6, Qt.PenStyle.DashLine))
        for c in cards:
            p.drawPolygon(vt.map(QPolygonF(c.mapToScene(QRectF(-2, -2, c.w + 4, c.h + 4)))))

    # --- круглое меню ---
    def _paint_popup(self, p, pop, r):
        cl = ease_in_out(clamp01(pop.out))
        c = pop.center
        dpr = p.device().devicePixelRatioF()
        p.save()
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        p.setOpacity(clamp01(pop.el / 0.18) * (1.0 - cl))           # доска вокруг темнеет
        dim = QRadialGradient(c, 150)
        for stop, a in ((0.0, 170), (20 / 150, 170), (1.0, 0)):
            dim.setColorAt(stop, QColor(0, 0, 0, a))
        p.fillRect(QRectF(r), dim)

        p.setOpacity(1.0 - cl)                                      # нитка от булавки за курсором
        h = pop.hover
        if h is not None and h.kind in ("color", "add"):
            col = pal(h.ci)
        else:
            col = pop.group.color() if pop.group is not None else QColor(*TWINE_TAN)
        tip = pop.tip + (c - pop.tip) * cl
        path = QPainterPath(c)
        path.quadTo((c + tip) / 2 + QPointF(0, 20), tip)
        p.setPen(QPen(col, 3.5, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawPath(path)

        for it, t0 in pop.gone:                                     # прошлая страница прячется в булавку
            k = clamp01((pop.el - t0) / 0.14)
            self._draw_item(p, it, pop.pos(it, MENU_DIST * (1.0 - 0.5 * k)), 1.0 - k, (1.0 - k) * (1.0 - cl), dpr)
        for it in pop.items:
            chosen = pop.closing and it is pop.chosen
            u = clamp01((pop.el - it.born) / MENU_OPEN)
            grow = 1 + 2.2 * (u - 1) ** 3 + 1.2 * (u - 1) ** 2
            pulse = 1.0 + math.sin(cl * math.pi) * 0.25 if chosen else 1.0 - cl
            scale = grow * (1.0 + it.hot * (0.2 if it.kind == "add" else 0.4)) * pulse
            pos = pop.pos(it, MENU_DIST * grow * (1.0 if chosen else 1.0 - cl))
            self._draw_item(p, it, pos, scale, 1.0 - cl ** 3 if chosen else 1.0 - cl, dpr)
            if it.kind == "color" and pop.group.ci == it.ci:        # точка под нынешним цветом
                p.setPen(Qt.PenStyle.NoPen)
                p.setBrush(QColor("white"))
                p.drawEllipse(pos + QPointF(0, 28), 3.5 * clamp01(grow), 3.5 * clamp01(grow))

        p.setOpacity(1.0 - cl)
        p.translate(c)
        draw_held_pin(p, 1.0)
        p.restore()

    def _draw_item(self, p, it, pos, scale, alpha, dpr):
        if scale <= 0.01 or alpha <= 0.01:
            return
        text = self._tag(it.group)[0] if it.kind == "add" else ""
        ci = it.group.ci if it.kind == "paint" else it.ci
        sprite = _sprite(it.kind, ci, text, dpr)
        p.save()
        p.setOpacity(min(1.0, alpha))
        p.translate(pos - QPointF(0, it.hot * 6))
        p.rotate(math.degrees(math.sin(it.angle) * (0.03 if it.kind == "add" else 0.12) * (1.0 - it.hot)))
        p.scale(scale, scale)
        p.drawPixmap(QRectF(-95, -35, 190, 70), sprite, QRectF(sprite.rect()))
        p.restore()


def create(view):
    return Groups(view)
