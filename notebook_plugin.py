import math
import random
import time

from PySide6.QtCore import QElapsedTimer, QEvent, QObject, QPointF, QRect, QRectF, Qt, QTimer
from PySide6.QtGui import (QColor, QCursor, QFont, QFontMetrics, QLinearGradient, QPainter, QPainterPath, QPen,
                           QPixmap, QTextLayout, QTextOption, QTransform)
from PySide6.QtWidgets import QGraphicsItem, QGraphicsSceneMouseEvent

import board as _board
from board import (PAD, PIN_Y, SHADOW_FAR, SHADOW_NEAR, Card, DossierText, InlineText, Shadow, bake_shadow, draw_pin,
                   hand_font, smooth01)

_VIEW = None              # вьюха доски: нужна вырванным листам (их создаёт и загрузка доски, без блокнота под рукой)

PAGES = 50
PAGE_W, PAGE_H = 300, 430
PEEK = 44                 # сколько закрытого блокнота торчит из-за правого края окна
COVER_BACK = 56           # ширина левой половины раскрытого блокнота: обложка и перевёрнутые страницы загнуты назад, из-за корешка виден лишь краешек
OPEN_TIME = 0.55          # выезд + открытие обложки, сек
FLIP_TIME = 0.55          # перелистывание, сек (страница делает полный оборот на левую половину)
FLIP_CAM = 1500.0         # расстояние до «камеры» при перелистывании: чем меньше, тем сильнее перспектива
FLIP_SEGS = 18            # на сколько полосок режем лист, чтобы он гнулся дугой
FLIP_BEND = 0.8           # насколько лист выгибается при перелистывании: 0 — жёсткая доска, ближе к 1 — гнётся как бумага
EDGE = 18                 # отступ текста от правого края страницы
MARGIN_X = 38             # красная линия поля
TOP = 46                  # верх страницы до первой линейки (место под кнопки)
BOT = 50                  # низ страницы: номер
BTN = 24                  # кнопки булавки и крестика
CORNER = 40               # уголок листания
MAX_PAGE_CHARS = 4000
ITEM_MAX = 300            # символов в одном пункте чек-листа
BOX = 14                  # квадратик пункта
TEAR_W = 16               # ширина полоски у левого края, за которую вырывают страницу
PERF_X = 8                # линия перфорации
PERF_Y0, PERF_Y1 = TOP - 6, PAGE_H - BOT
PERF_STEP = 7             # шаг между дырочками перфорации
PULSE_TIME = 2.2          # сек: перфорация дважды мигает, когда блокнот открылся (подсказка, что за неё тянут)

INK = QColor("#1f2f52")
INK_DONE = QColor(31, 47, 82, 120)
PAPER_EDGE = QColor("#d8cfae")
BACK_PAPER = QColor("#ebe3c8")      # оборотная сторона страницы


def mix_rgba(a, b, k):
    """Цвет между двумя (r, g, b, a): k=0 — первый, k=1 — второй."""
    return QColor(*[int(x + (y - x) * k) for x, y in zip(a, b)])


def quad_coeffs(w, h, q):
    """Коэффициенты проективного преобразования прямоугольника 0..w x 0..h в четырёхугольник q
    (верх-лево, верх-право, низ-право, низ-лево). Порядок — как у QTransform(m11..m33)."""
    (x0, y0), (x1, y1), (x2, y2), (x3, y3) = q
    dx1, dx2, dx3 = x1 - x2, x3 - x2, x0 - x1 + x2 - x3
    dy1, dy2, dy3 = y1 - y2, y3 - y2, y0 - y1 + y2 - y3
    det = dx1 * dy2 - dx2 * dy1
    if (abs(dx3) < 1e-9 and abs(dy3) < 1e-9) or abs(det) < 1e-12:      # параллелограмм — обычное аффинное
        g = hh = 0.0
        a, b, d, e = x1 - x0, x3 - x0, y1 - y0, y3 - y0
    else:
        g = (dx3 * dy2 - dx2 * dy3) / det
        hh = (dx1 * dy3 - dx3 * dy1) / det
        a, b = x1 - x0 + g * x1, x3 - x0 + hh * x3
        d, e = y1 - y0 + g * y1, y3 - y0 + hh * y3
    return (a / w, d / w, g / w, b / h, e / h, hh / h, x0, y0, 1.0)


def quad_xform(w, h, q):
    return QTransform(*quad_coeffs(w, h, q))


def ease_flip(t):
    """Лист сначала нехотя отрывается, потом набирает ход."""
    return 0.55 * smooth01(t) + 0.45 * t * t


class RuledText(DossierText):
    """Тот же текст, что в досье, но строки стоят строго по линейке: каждая на своём шаге step."""

    def __init__(self, font, width, step):
        self.step = step                                      # set_text зовётся из конструктора — шаг нужен заранее
        super().__init__(font, width, True)

    def set_text(self, text):
        lay = QTextLayout(text.replace("\n", "\u2028"), self.font)
        opt = QTextOption()
        opt.setWrapMode(QTextOption.WrapMode.WrapAtWordBoundaryOrAnywhere)
        lay.setTextOption(opt)
        lay.beginLayout()
        n = 0
        while True:
            line = lay.createLine()
            if not line.isValid():
                break
            line.setLineWidth(self.width)
            line.setPosition(QPointF(0.0, n * self.step))
            n += 1
        lay.endLayout()
        self.lay = lay
        self.offs = [0.0] * lay.lineCount()
        self.h = max(n, 1) * self.step

    def pos_at(self, x, y):
        n = self.lay.lineCount()
        if n == 0:
            return 0
        line = self.lay.lineAt(max(0, min(n - 1, int(y // self.step))))
        return line.xToCursor(x - self._off(line))

    def move_vertical(self, pos, d):
        cx, cy, _ = self.caret_xy(pos)
        i = int(round(cy / self.step)) + d
        if i < 0 or i >= self.lay.lineCount():
            return None
        return self.pos_at(cx, i * self.step + 1.0)


_STYLE = None


def page_style():
    """Шрифты и размеры страницы: одни и те же у блокнота и у вырванных листов; считаем один раз."""
    global _STYLE
    if _STYLE is None:
        font = hand_font(12)
        fm = QFontMetrics(font)
        step = max(26, fm.height() + 4)
        text_x = MARGIN_X + 10
        num = QFont("Georgia")
        num.setPointSize(10)
        num.setItalic(True)
        title = QFont("Georgia")
        title.setPointSize(15)
        title.setBold(True)
        _STYLE = {"font": font, "step": step, "asc": fm.ascent(), "text_x": text_x,
                  "text_w": PAGE_W - text_x - EDGE, "max_lines": max(1, int((PAGE_H - TOP - BOT) // step)),
                  "text_y": TOP + step - 5 - fm.ascent(), "num_font": num, "title_font": title}
    return _STYLE


def back_color(frac):
    """Цвет оборотной стороны страницы на расстоянии frac (0..1) от корешка: у переплёта темнее."""
    stops = ((0.0, (0xd9, 0xd0, 0xb0)), (0.12, (0xeb, 0xe3, 0xc8)), (1.0, (0xf0, 0xe9, 0xd2)))
    for (f0, c0), (f1, c1) in zip(stops, stops[1:]):
        if frac <= f1:
            k = max(0.0, (frac - f0) / (f1 - f0))
            return QColor(*[int(a + (b - a) * k) for a, b in zip(c0, c1)])
    return QColor(*stops[-1][1])


class PageShadow(Shadow):
    """Тень вырванного листа: слева чуть короче (на среднюю глубину зубцов), чтобы её край не торчал из-под рваного
    края листа. Укорачиваем самой тенью, а не обрезкой, поэтому слева она остаётся мягкой, в том числе когда лист поднят."""
    OFFX = 5.0


def rip_points(seed):
    """Рваный край слева: один и тот же у вырванного листа и у обрывка, который остался в блокноте."""
    rnd = random.Random(int(seed) * 7919 + 13)
    return [(rnd.uniform(1.0, 8.0), float(yy)) for yy in range(0, PAGE_H + 15, 14)]


def rip_path(seed):
    """Контур вырванного листа (рваный левый край)."""
    pts = rip_points(seed)
    path = QPainterPath()
    path.moveTo(pts[0][0], 0.0)
    for x, yy in pts[1:]:
        path.lineTo(x, min(yy, float(PAGE_H)))
    path.lineTo(PAGE_W, PAGE_H)
    path.lineTo(PAGE_W, 0)
    path.closeSubpath()
    return path


def stub_path(seed):
    """Обрывок, оставшийся в блокноте на месте вырванной страницы."""
    pts = rip_points(seed)
    path = QPainterPath()
    path.moveTo(0.0, 0.0)
    for x, yy in pts:
        path.lineTo(x, min(yy, float(PAGE_H)))
    path.lineTo(0.0, PAGE_H)
    path.closeSubpath()
    return path


class Item:
    """Пункт чек-листа."""
    __slots__ = ("text", "done", "box")

    def __init__(self, text="", done=False):
        self.text, self.done, self.box = text, done, None


class Page:
    """Страница: либо текст, либо чек-лист (хранится что-то одно, при переключении содержимое переводится)."""
    __slots__ = ("mode", "text", "items", "card")

    def __init__(self):
        self.mode, self.text, self.items = "text", "", []
        self.card = None                                      # вырвана на доску: карточка, где сейчас лежит содержимое


class PageEditMixin(InlineText):
    """Правка страницы — общее у блокнота (PageEditor) и у вырванного листа на доске (PageCard).
    Хозяин даёт self.nb — то, что хранит страницу и умеет её менять (Notebook или SoloPage).
    Поле "t" — текст страницы, поля "i0", "i1"... — пункты чек-листа."""
    _prev_caret = 0

    def ed_fields(self):
        pg = self.nb.page()
        return ["t"] if pg.mode == "text" else ["i%d" % n for n in range(len(pg.items))]

    def ed_get(self, k):
        pg = self.nb.page()
        if k == "t":
            return pg.text
        n = self.nb.item_index(k)
        return pg.items[n].text if n is not None and n < len(pg.items) else ""

    def ed_put(self, k, v):
        if k == "t":
            self.nb.set_text(self.nb.cur, v)
        else:
            n = self.nb.item_index(k)
            if n is not None:
                self.nb.set_item_text(n, v)

    def ed_box(self, k):
        if k == "t":
            return self.nb.box(self.nb.cur)
        return self.nb.item_box(self.nb.page().items[self.nb.item_index(k)])

    def ed_max(self, k):
        return MAX_PAGE_CHARS if k == "t" else ITEM_MAX

    def ed_multi(self, k):
        return k == "t"

    def ed_relayout(self):
        pass

    def ed_finish(self):
        pass

    def _ed_changed(self):
        if self.nb.rejected:                                  # страница заполнена: символ не влез, каретка стоит
            self.nb.rejected = False
            self.caret = self._prev_caret
        pc = getattr(self.nb, "pending_caret", None)
        if pc is not None:                                    # лишнее уехало на следующую страницу: каретка там, где продолжать
            self.nb.pending_caret = None
            self.caret = pc
        if self.edit is not None:
            self.caret = min(self.caret, len(self.ed_get(self.edit)))
        super()._ed_changed()

    def key_press(self, e):
        K = Qt.Key
        key, mods = e.key(), e.modifiers()
        nb = self.nb
        pg = nb.page()
        i = nb.item_index(self.edit) if self.edit is not None else None
        if pg.mode == "list" and i is not None and i < len(pg.items):
            ctrl = bool(mods & (Qt.KeyboardModifier.ControlModifier | Qt.KeyboardModifier.MetaModifier))
            it, c = pg.items[i], self.caret
            if key in (K.Key_Return, K.Key_Enter) and not ctrl:
                if not it.text and i == len(pg.items) - 1:    # Enter на пустом последнем пункте — список закончился
                    self.scene().end_edit()
                elif nb.split_item(i, c):                     # хвост строки уезжает в новый пункт ниже
                    self.edit, self.caret = "i%d" % (i + 1), 0
                    self._touch()
                return
            if key == K.Key_Backspace and c == 0:             # в начале пункта: склеить с предыдущим / убрать пустой
                r = nb.join_prev(i)
                if r is not None:
                    self.edit, self.caret = "i%d" % r[0], r[1]
                    self._touch()
                return
            if key in (K.Key_Up, K.Key_Down):
                box = nb.item_box(it)
                if box.move_vertical(c, -1 if key == K.Key_Up else 1) is None:
                    j = i - 1 if key == K.Key_Up else i + 1
                    if 0 <= j < len(pg.items):                # край пункта — прыгаем в соседний, в ту же колонку
                        nxt = pg.items[j]
                        ty = (nb.item_lines(nxt) - 1) * nb.step + 1.0 if key == K.Key_Up else 1.0
                        self.edit = "i%d" % j
                        self.caret = nb.item_box(nxt).pos_at(box.caret_xy(c)[0], ty)
                        self._touch()
                        return
        self._prev_caret = self.caret
        super().key_press(e)


class PageEditor(PageEditMixin, QObject):
    """Ввод на странице блокнота: движок тот же, что у записок на доске, только хозяин — блокнот, а не карточка."""

    def __init__(self, nb):
        QObject.__init__(self, nb.view)
        self.nb = nb
        self.edit = None
        self.caret = 0
        self.caret_on = True
        self._prev_caret = 0
        self._ed_init()

    def scene(self):
        return self.nb.view.scene()

    def update(self):
        self.nb.dirty_area()

    def key_press(self, e):
        K = Qt.Key
        if e.key() in (K.Key_PageUp, K.Key_PageDown):
            self.nb.flip_by(-1 if e.key() == K.Key_PageUp else 1)
            return
        super().key_press(e)

    # --- начало и конец ввода ---
    def begin_edit(self, target=None, caret=None):
        fields = self.ed_fields()
        if not fields:
            return
        sc = self.scene()
        if sc.editing is not None and sc.editing is not self:
            sc.end_edit()
        sc.editing = self
        self.edit = target if target in fields else fields[0]
        n = len(self.ed_get(self.edit))
        self.caret = n if caret is None else max(0, min(n, caret))
        self.caret_on = True
        self._blink.start()
        self.nb.view.setFocus()
        self.update()

    def retarget(self):
        """Страница сменилась, пока печатали: продолжаем на новой."""
        fields = self.ed_fields()
        if not fields:
            self.scene().end_edit()
            return
        self.edit, self.caret = fields[0], 0
        self._touch()

    def stop_edit(self):
        if self.edit is None:
            return
        self.edit = None
        self._blink.stop()
        self.caret_on = True
        self.nb.prune_empty()
        self.update()


class Notebook:
    hot_zone = None         # над чем сейчас мышь (см. zone): подсветка перфорации и кнопок
    pulse = None            # сколько секунд мигает перфорация после открытия (None — не мигает)

    def __init__(self, view):
        self.view = view
        self.pages = [Page() for _ in range(PAGES)]
        self.cur = 0
        self.pinned = False
        self.t = self.tt = 0.0              # раскрытость сейчас и куда идём (0 — закрыт, 1 — открыт)
        self.rx = None                      # расстояние от правого края окна до правого края открытой страницы
        self.y = None                       # верх блокнота
        self.flip = None                    # идёт перелистывание: [откуда, куда, ход 0..1]
        self.drag = None                    # тащат блокнот: [точка нажатия, rx, y, сдвинули ли]
        self.pressed = False
        self.hover_any = False
        self.rejected = False
        self.pending_caret = None                            # куда поставить каретку, когда лишний текст уехал на следующую страницу
        self._cursor = None
        self._last = QRect()
        self._boxes = {}
        self.shadow = None
        self.shadow_l = None                # тень загнутой назад левой половины

        self.fg = []                        # вырванные листы, которые сейчас тащат или которые возвращаются: рисуем поверх блокнота
        self.lifted = []                    # предметы связки, которые вместо сцены рисует блокнот
        self.lift_timer = QTimer(view)      # сцена за ними не следит, поэтому перерисовку просим сами
        self.lift_timer.setTimerType(Qt.TimerType.PreciseTimer)   # обычный на Windows даёт кадры через раз
        self.lift_timer.setInterval(16)
        self.lift_timer.timeout.connect(self._sync_lift)
        self.left_press = False             # нажали на левую (уже перевёрнутую) половину: щелчок листает назад
        self.tear_start = None              # нажали на левый край страницы: ждём, потянут ли
        self.tearing = None                 # вырванный лист, который сейчас ведём рукой
        self.drop_hot = False               # над блокнотом несут вырванный лист
        self.toast = None                   # короткая подсказка: (текст, до какого момента показывать)
        self._init_style()

        self.editor = PageEditor(self)
        self.clock = QElapsedTimer()
        self.timer = QTimer(view)
        self.timer.setInterval(16)
        self.timer.timeout.connect(self._tick)

    def _init_style(self):
        for k, v in page_style().items():
            setattr(self, k, v)

    def page_no(self, i):
        return i + 1

    def is_torn(self, pg):
        """Страница вырвана и её лист ещё лежит на доске. Лист с доски удалили — страница снова свободна."""
        c = pg.card
        if c is None:
            return False
        sc = self.view.scene()
        if c.scene() is sc and c in sc.cards:
            return True
        pg.card = None
        return False

    # ------------------------------------------------------------------ геометрия
    def vw(self):
        return self.view.viewport().width()

    def vh(self):
        return self.view.viewport().height()

    def layout(self):
        """Ставит блокнот по умолчанию и держит его в окне. False — окно ещё не показано."""
        if not self.view.isVisible():
            return False
        w, h = self.vw(), self.vh()
        rx_max = max(8.0, w - PAGE_W - COVER_BACK - 8.0)
        y_max = max(8.0, h - PAGE_H - 8.0)
        if self.rx is None:
            self.rx = min(rx_max, 40.0)
        if self.y is None:
            self.y = min(y_max, max(8.0, (h - PAGE_H) / 2 + 60.0))
        self.rx = max(8.0, min(rx_max, self.rx))
        self.y = max(8.0, min(y_max, self.y))
        return True

    def ox(self):
        """Левый край (корешок) раскрытой страницы."""
        return self.vw() - PAGE_W - self.rx

    def spine_x(self):
        closed = self.vw() - PEEK
        return closed + (self.ox() - closed) * smooth01(self.t / 0.55)

    def is_open(self):
        return self.tt == 1.0 and self.t >= 0.99

    def zone(self, pos):
        """Что под курсором: peek / left / drag / close / pin / mode / next / prev / tear / text / check / add / page / None."""
        if not self.layout():
            return None
        y = self.y
        if self.tt == 0.0:                                    # закрыт (или закрывается): торчит полоска у края
            sx = self.spine_x()
            return "peek" if QRectF(sx, y, max(float(PEEK), self.vw() - sx), PAGE_H).contains(pos) else None
        ox = self.ox()
        if QRectF(ox - COVER_BACK, y, COVER_BACK, PAGE_H).contains(pos):
            return "left"                                     # левая половина: щелчок листает назад, потянул — двигает блокнот
        if not QRectF(ox, y, PAGE_W, PAGE_H).contains(pos):
            return None
        if QRectF(ox + PAGE_W - 34, y + 10, BTN, BTN).contains(pos):
            return "close"
        if QRectF(ox + PAGE_W - 64, y + 10, BTN, BTN).contains(pos):
            return "pin"
        if QRectF(ox + PAGE_W - 94, y + 10, BTN, BTN).contains(pos):
            return "mode"
        if self.has_next() and QRectF(ox + PAGE_W - CORNER, y + PAGE_H - CORNER, CORNER, CORNER).contains(pos):
            return "next"
        if self.has_prev() and QRectF(ox, y + PAGE_H - CORNER, CORNER, CORNER).contains(pos):
            return "prev"
        torn = self.is_torn(self.pages[self.cur])
        if not torn and QRectF(ox, y + TOP - 6, 16, PAGE_H - TOP - BOT + 6).contains(pos):
            return "tear"                                     # левый край с дырочками: за него страницу вырывают
        if not torn and QRectF(ox + 16, y + TOP - 6, PAGE_W - 22, PAGE_H - TOP - BOT + 6).contains(pos):
            if self.pages[self.cur].mode == "list":
                h = self.list_hit(pos)
                if h is not None and h[0] in ("check", "add"):
                    return h[0]
            return "text"
        if pos.y() - y < TOP - 6:
            return "drag"
        return "page"

    # ------------------------------------------------------------------ страницы
    def page(self):
        return self.pages[self.cur]

    @staticmethod
    def item_index(key):
        if key and key[0] == "i":
            try:
                return int(key[1:])
            except ValueError:
                return None
        return None

    def box(self, i):
        b = self._boxes.get(i)
        if b is None:
            b = self._boxes[i] = RuledText(self.font, self.text_w, self.step)
            b.set_text(self.pages[i].text)
        return b

    def set_text(self, i, v):
        pg = self.pages[i]
        old = pg.text
        if v == old:
            return
        b = self.box(i)
        b.set_text(v)
        if b.lay.lineCount() > self.max_lines:                # страница кончилась
            b.set_text(old)
            if not self._spill(i, v, old):                    # следующая занята (или её нет) — как на бумаге, больше не влезает
                self.rejected = True
            return
        pg.text = v
        self.view.scene().mark_dirty()

    def _spill(self, i, v, old):
        """Печатают, а страница кончилась: если следующая пуста, лишнее (слово целиком, а не обрубок) уезжает на неё,
        страница переворачивается, и ввод продолжается уже там. Заполнилась и она — так же дальше."""
        ed = self.editor
        if i != self.cur or ed.edit != "t" or len(v) <= len(old):
            return False
        j = self.neighbor(i, 1)
        nxt = self.pages[j]
        if j == i or nxt.mode != "text" or nxt.text.strip():
            return False
        b = self.box(i)
        lo, hi = 0, len(v) - 1                                # v целиком не влезает: ищем самую длинную голову, что влезает
        while lo < hi:
            mid = (lo + hi + 1) // 2
            b.set_text(v[:mid])
            if b.lay.lineCount() <= self.max_lines:
                lo = mid
            else:
                hi = mid - 1
        k = lo
        if v[k] in " \n":                                      # упёрлись в пробел или Enter: он остаётся «между страниц»
            cut, start = k, k + 1
        else:
            sp = max(v.rfind(" ", 0, k), v.rfind("\n", 0, k))
            cut, start = (sp, sp + 1) if sp >= 0 else (k, k)   # слово целиком уезжает; нет пробелов вовсе — режем как есть
        head, tail = v[:cut], v[start:]
        bj = self.box(j)
        bj.set_text(tail)
        if bj.lay.lineCount() > self.max_lines:               # хвост не влез и на пустую страницу (огромная вставка)
            bj.set_text(nxt.text)
            b.set_text(old)
            return False
        b.set_text(head)
        self.pages[i].text, nxt.text = head, tail
        self.view.scene().mark_dirty()
        c_new = min(len(v), ed._prev_caret + len(v) - len(old))     # где каретка после ввода
        if c_new >= start:                                    # печатали в уехавшей части — листаем следом
            self.flip_to(j)
            self.pending_caret = max(0, min(len(tail), c_new - start))
        else:                                                 # вставили в середину: хвост уехал, а каретка осталась тут
            self.pending_caret = min(c_new, len(head))
        return True

    # --- чек-лист ---
    def item_box(self, it):
        if it.box is None:
            it.box = RuledText(self.font, self.text_w, self.step)
            it.box.set_text(it.text)
        return it.box

    def item_lines(self, it):
        return max(1, self.item_box(it).lay.lineCount())

    def total_lines(self, pg):
        return sum(self.item_lines(it) for it in pg.items)

    def _set_item(self, it, text):
        it.text = text
        self.item_box(it).set_text(text)

    def set_item_text(self, idx, v):
        pg = self.page()
        it = pg.items[idx]
        old = it.text
        if v == old:
            return
        self._set_item(it, v)
        if self.total_lines(pg) > self.max_lines:             # страница кончилась
            self._set_item(it, old)
            self.rejected = True
            return
        self.view.scene().mark_dirty()

    def insert_item(self, idx, text="", done=False):
        pg = self.page()
        it = Item(text, done)
        pg.items.insert(idx, it)
        if self.total_lines(pg) > self.max_lines:
            pg.items.pop(idx)
            return False
        self.view.scene().mark_dirty()
        return True

    def split_item(self, idx, c):
        """Enter внутри пункта: всё после каретки уезжает в новый пункт ниже."""
        it = self.page().items[idx]
        old = it.text
        self._set_item(it, old[:c])
        if self.insert_item(idx + 1, old[c:]):
            return True
        self._set_item(it, old)                               # места нет — всё как было
        return False

    def join_prev(self, idx):
        """Backspace в начале пункта. Возвращает (новый индекс пункта, каретка) или None, если делать нечего."""
        pg = self.page()
        it = pg.items[idx]
        if idx == 0:
            if not it.text and len(pg.items) > 1:             # пустой первый просто убираем
                pg.items.pop(0)
                self.view.scene().mark_dirty()
                return (0, 0)
            return None
        prev = pg.items[idx - 1]
        old = prev.text
        pg.items.pop(idx)
        self._set_item(prev, old + it.text)
        if self.total_lines(pg) > self.max_lines:
            pg.items.insert(idx, it)
            self._set_item(prev, old)
            return None
        self.view.scene().mark_dirty()
        return (idx - 1, len(old))

    def toggle_done(self, idx):
        it = self.page().items[idx]
        it.done = not it.done
        self.view.scene().mark_dirty()
        self.dirty_area()

    def prune_empty(self, i=None):
        """Пустые пункты, оставшиеся после ввода, убираем: пустой чекбокс на странице ни к чему."""
        pg = self.pages[self.cur if i is None else i]
        if pg.mode != "list":
            return
        keep = [it for it in pg.items if it.text.strip() or it.done]
        if len(keep) != len(pg.items):
            pg.items = keep
            self.view.scene().mark_dirty()

    def list_hit(self, pos):
        return self.list_hit_local(pos.x() - self.ox(), pos.y() - self.y)

    def list_hit_local(self, lx, ly):
        """Чек-лист: что под точкой (координаты — от левого верхнего угла страницы).
        ("check", n) / ("item", n, первая строка) / ("add", None, строка) / None."""
        pg = self.page()
        k = int((ly - TOP) // self.step)
        if k < 0:
            return None
        start = 0
        for idx, it in enumerate(pg.items):
            n = self.item_lines(it)
            if start <= k < start + n:
                if k == start and lx < self.text_x - 4:
                    return ("check", idx)
                return ("item", idx, start)
            start += n
        if k == start and start < self.max_lines:
            return ("add", None, start)
        return None

    def toggle_mode(self):
        """Текст <-> чек-лист. Содержимое переводится: строки становятся пунктами и обратно.
        Отметка «сделано» в тексте пишется как «[x] » в начале строки — так она не теряется."""
        if self.is_torn(self.pages[self.cur]):
            return
        sc = self.view.scene()
        if sc.editing is self.editor:
            sc.end_edit()
        i = self.cur
        pg = self.pages[i]
        if pg.mode == "text":
            items = []
            for ln in pg.text.split("\n"):
                s = ln.strip()
                if not s:
                    continue
                done = s[:4].lower() == "[x] "
                if done or s[:4] == "[ ] ":
                    s = s[4:].strip()
                items.append(Item(s[:ITEM_MAX], done))
            pg.mode, pg.items, pg.text = "list", items, ""
            while pg.items and self.total_lines(pg) > self.max_lines:
                pg.items.pop()
        else:
            text = "\n".join(("[x] " if it.done else "") + it.text for it in pg.items)
            plain = "\n".join(it.text for it in pg.items)
            pg.mode, pg.items, pg.text = "text", [], text
            self._boxes.pop(i, None)
            if self.box(i).lay.lineCount() > self.max_lines:  # с пометками не влезло — без них
                pg.text = plain
                self._boxes.pop(i, None)
        self._boxes.pop(i, None)
        self.view.scene().mark_dirty()
        self.dirty_area()

    def neighbor(self, i, d):
        """Страница блокнота, которая на |d| шагов дальше i (d < 0 — назад). Вырванных в блокноте нет: их пропускаем.
        Дальше идти некуда — вернёт то, до чего дошла."""
        step = 1 if d > 0 else -1
        j = i
        for _ in range(abs(d)):
            k = j + step
            while 0 <= k < PAGES and self.is_torn(self.pages[k]):
                k += step
            if not 0 <= k < PAGES:
                break
            j = k
        return j

    def nearest_open(self, i):
        """Ближайшая страница, которая лежит в блокноте (после вырывания открываем следующую, а если её нет — прежнюю)."""
        if not self.is_torn(self.pages[i]):
            return i
        for d in (1, -1):
            j = self.neighbor(i, d)
            if j != i:
                return j
        return i

    def has_next(self):
        return self.neighbor(self.cur, 1) != self.cur

    def has_prev(self):
        return self.neighbor(self.cur, -1) != self.cur

    def left_count(self, i):
        """Сколько страниц лежит слева от i (вырванных среди них нет)."""
        return sum(1 for j in range(i) if not self.is_torn(self.pages[j]))

    def flip_by(self, d):
        self.flip_to(self.neighbor(self.cur, d))

    def flip_to(self, new):
        if new == self.cur or not 0 <= new < PAGES:
            return
        self.prune_empty(self.cur)                            # уходим со страницы — пустые пункты за собой убираем
        moving = self.cur if new > self.cur else new          # листом становится та, что младше: вперёд уходит текущая, назад приходит прежняя
        pm, dpr = self._snap(moving)
        self.flip = [self.cur, new, 0.0, pm, dpr]
        self.cur = new
        if self.editor.edit is not None:                      # печатали — продолжаем печатать на новой странице
            self.editor.retarget()
        self.wake()
        self.dirty_area()

    def _snap(self, i):
        """Снимок страницы в картинку: переворачиваем картинку, а не пересчитываем текст на каждом кадре."""
        dpr = max(1.0, float(self.view.devicePixelRatioF()))
        pm = QPixmap(int(math.ceil(PAGE_W * dpr)), int(math.ceil(PAGE_H * dpr)))
        pm.fill(Qt.GlobalColor.transparent)
        q = QPainter(pm)
        q.scale(dpr, dpr)
        q.setRenderHint(QPainter.RenderHint.Antialiasing)
        self._page(q, i, 0.0, 0.0)
        q.end()
        return pm, dpr

    def open(self):
        self.tt = 1.0
        self.pulse = 0.0                                      # как только раскроется — перфорация мигнёт
        self.wake()

    def close(self):
        sc = self.view.scene()
        if sc.editing is self.editor:
            sc.end_edit()
        self.tt = 0.0
        self.drag = None
        self.pulse = None
        self.wake()

    # ------------------------------------------------------------------ анимация
    def wake(self):
        if not self.timer.isActive():
            self.clock.restart()
            self.timer.start()

    def _tick(self):
        dt = min(0.05, self.clock.restart() / 1000.0)
        active = False
        if self.t != self.tt:
            d = dt / OPEN_TIME
            self.t = min(self.tt, self.t + d) if self.tt > self.t else max(self.tt, self.t - d)
            active = True
        if self.flip is not None:
            self.flip[2] += dt / FLIP_TIME
            active = True
            if self.flip[2] >= 1.0:
                self.flip = None
        if self.pulse is not None and self.is_open():
            self.pulse += dt
            active = True
            if self.pulse >= PULSE_TIME:
                self.pulse = None
        self.dirty_area()
        if not active:
            self.timer.stop()

    def dirty_area(self):
        """Перерисовать то место, где блокнот был, и то, где стал."""
        if not self.layout():
            return
        sx = self.spine_x()
        new = QRectF(sx - COVER_BACK - 40, self.y - 80, COVER_BACK + PAGE_W + 100, PAGE_H + 160).toAlignedRect()
        if self.toast is not None:
            new = new.united(QRect(0, int(self.y), self.vw(), 120))
        self.view.viewport().update(new.united(self._last))
        self._last = new

    # ------------------------------------------------------------------ рисование
    def paint(self, p, r):
        if not self.layout():
            return
        sx, y = self.spine_x(), self.y
        self._paint_body(p, sx, y)
        self._paint_lifted(p)                                 # несомый лист — поверх блокнота, тем же painter'ом
        if self.drop_hot:
            self._glow(p, sx, y)
        self._toast(p, sx, y)

    def _paint_body(self, p, sx, y):
        """Сам блокнот: тень, обложка, страницы, кнопки."""
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        if self.shadow is None:
            self.shadow = bake_shadow(PAGE_W + 8, PAGE_H + 8, 16, 2, 0.55)
        p.drawPixmap(QPointF(sx - 4 - PAD + 5, y - 4 - PAD + 9), self.shadow)
        p.setPen(Qt.PenStyle.NoPen)
        for k in (3, 2, 1):                                   # толщина блокнота: торчащие снизу и справа края листов
            p.setBrush(PAPER_EDGE if k % 2 else QColor("#c9bf9a"))
            p.drawRoundedRect(QRectF(sx + k * 1.6, y + k * 1.6, PAGE_W, PAGE_H), 3, 3)

        cv = smooth01((self.t - 0.4) / 0.6)                   # обложка распахивается влево вокруг корешка
        c = math.cos(cv * math.pi)
        if c < 0.0:                                           # обложка уже по левую руку: загнута назад, на ней лежат перевёрнутые страницы
            e = -c
            # откинутая обложка не ложится плашмя, а сворачивается к корешку: в разгаре взмаха шире, в конце — узкая полоска
            wpx = PAGE_W * e * (1.0 - (1.0 - COVER_BACK / PAGE_W) * smooth01(e))
            if self.t > 0.85:
                if self.shadow_l is None:
                    self.shadow_l = bake_shadow(COVER_BACK + 8, PAGE_H + 8, 16, 2, 0.55)
                p.setOpacity(smooth01((self.t - 0.85) / 0.15))
                p.drawPixmap(QPointF(sx - COVER_BACK - 4 - PAD + 5, y - 4 - PAD + 9), self.shadow_l)
                p.setOpacity(1.0)
            p.save()
            p.translate(sx, y)
            p.scale(-wpx / COVER_BACK, 1.0)                   # внутри x растёт от корешка наружу (влево)
            under = self.cur if self.flip is None else min(self.flip[0], self.flip[1])
            self._left_stack(p, self.left_count(under))
            p.restore()

        if self.t > 0.0:                                      # закрытый блокнот страниц не показывает — они под обложкой
            if self.flip is None:
                self._page(p, self.cur, sx, y, live=True)
            else:
                self._paint_flip(p, sx, y, self.flip)

        if c >= 0.0 and abs(c) > 0.004:                       # закрытая обложка закрывает страницу
            p.save()
            p.translate(sx, y)
            p.scale(c, 1.0)
            self._cover(p, back=False)
            p.restore()
        if self.is_open():
            self._ui(p, sx, y, self.flip is None)

    def fg_add(self, card):
        if card not in self.fg:
            self.fg.append(card)
        if not getattr(card, "_lift_hooked", False):          # перерисовка сразу после шага качания, а не вразнобой
            card._lift_hooked = True
            card.timer.timeout.connect(self._sync_lift)
        self.lift_timer.start()
        self._sync_lift()

    def _bundle(self):
        """Несомые листы и всё, что к ним скреплено (карточки, скрепки, нитки, тени), в порядке наложения на доске."""
        sc = self.view.scene()
        self.fg = [c for c in self.fg if c.scene() is sc]
        items, seen = [], set()

        def add(it):
            if id(it) not in seen and it.scene() is sc:
                seen.add(id(it))
                items.append(it)

        for c in self.fg:
            for k in [c] + list(c._followers):
                add(k.shadow)
                add(k)
                for cl in k.clips:
                    if not cl.dead:
                        add(cl.under)
                        add(cl.over)
                for t in k.threads:
                    add(t)
        items.sort(key=lambda it: it.zValue())
        return items

    def _sync_lift(self):
        """Пока связка задевает блокнот, сцена её не рисует (ItemHasNoContents: мышь при этом работает),
        а рисует блокнот поверх себя. Каждый предмет попадает на экран ровно один раз — двойных теней нет.
        Флаги меняются только здесь, вне отрисовки, чтобы не было кадра с дыркой или дублем."""
        items = self._bundle()
        want = []
        if items and self.layout():
            area = QRectF(self.spine_x() - COVER_BACK - 40, self.y - 80, COVER_BACK + PAGE_W + 100, PAGE_H + 160)
            vt = self.view.viewportTransform()
            if any(it.isVisible() and vt.mapRect(it.sceneBoundingRect()).intersects(area) for it in items):
                want = items
        flag = QGraphicsItem.GraphicsItemFlag.ItemHasNoContents
        keep = {id(it) for it in want}
        had = {id(it) for it in self.lifted}
        for it in self.lifted:
            if id(it) not in keep:                            # возвращаем сцене
                it.setFlag(flag, False)
                it.update()
        for it in want:
            if id(it) not in had:
                it.setFlag(flag, True)
        changed = bool(want or self.lifted)
        self.lifted = want
        if not self.fg:
            self.lift_timer.stop()
        if changed:
            self.view.viewport().update()

    def _paint_lifted(self, p):
        if not self.lifted:
            return
        sc = self.view.scene()
        vt = self.view.viewportTransform()
        for it in self.lifted:
            if it.scene() is not sc or not it.isVisible():
                continue
            p.save()
            p.setRenderHint(QPainter.RenderHint.Antialiasing)
            p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
            p.setRenderHint(QPainter.RenderHint.TextAntialiasing)
            p.setBrush(Qt.BrushStyle.NoBrush)                  # как у сцены: иначе нитка зальётся бумагой блокнота
            p.setPen(Qt.PenStyle.SolidLine)
            p.setTransform(it.sceneTransform() * vt)
            p.setOpacity(max(0.0, min(1.0, it.effectiveOpacity())))
            it.paint(p, None, None)
            p.restore()

    def _glow(self, p, sx, y):
        """Над блокнотом несут вырванный лист: показываем, что сюда его можно бросить."""
        p.save()
        p.setPen(QPen(QColor(255, 200, 90, 230), 3.0))
        p.setBrush(QColor(255, 200, 90, 40))
        if self.tt == 0.0 and self.t < 0.05:
            p.drawRoundedRect(QRectF(self.vw() - PEEK, y, PEEK + 8, PAGE_H), 5, 5)
        else:
            p.drawRoundedRect(QRectF(sx - COVER_BACK - 2, y - 2, COVER_BACK + PAGE_W + 4, PAGE_H + 4), 5, 5)
        p.restore()

    def _toast(self, p, sx, y):
        t = self.toast
        if t is None or time.monotonic() > t[1]:
            return
        p.save()
        p.setFont(self.num_font)
        w = QFontMetrics(self.num_font).horizontalAdvance(t[0]) + 28
        x = max(8.0, min(self.vw() - w - 8.0, sx + PAGE_W / 2.0 - w / 2.0))
        r = QRectF(x, y + 56, w, 30)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(30, 22, 16, 225))
        p.drawRoundedRect(r, 6, 6)
        p.setPen(QColor("#f3ecd6"))
        p.drawText(r, Qt.AlignmentFlag.AlignCenter, t[0])
        p.restore()

    def show_toast(self, text):
        self.toast = (text, time.monotonic() + 2.2)
        QTimer.singleShot(2400, self.dirty_area)                # погаснет и перерисуется
        self.dirty_area()

    def _paint_flip(self, p, sx, y, fl):
        """Страница делает полный оборот вокруг корешка: поднимается, встаёт в перспективе, переваливается и ложится
        на левую половину блокнота (на стопку, где видна обложка). Вперёд — слева направо, назад — обратно.
        Лист гнётся дугой, как бумага: свободный край идёт впереди, у корешка отстаёт (наклон полосок растёт
        равномерно от корешка к краю — получается дуга постоянной кривизны); на страницу под ним падает тень."""
        i0, i1, prog, pm, dpr = fl
        forward = i1 > i0
        t = max(0.0, min(1.0, prog))
        ang = math.pi * ease_flip(t if forward else 1.0 - t)  # 0 — лежит справа, π — легла слева
        self._page(p, max(i0, i1), sx, y)                     # справа под листом: следующая (вперёд) или текущая (назад)
        bend = FLIP_BEND * math.sin(ang)                      # посреди оборота изгиб сильнейший, у краёв (лежит ровно) — нулевой
        n = FLIP_SEGS
        w = PAGE_W / n
        comp = 1.0                                            # перевалившись за корешок, лист не ложится плашмя, а сворачивается в узкую загнутую стопку
        if ang > math.pi / 2:
            comp = 1.0 - (1.0 - COVER_BACK / PAGE_W) * smooth01((ang - math.pi / 2) / (math.pi / 2))
        pts, phis = [(0.0, 0.0)], []
        for j in range(n):
            phi = ang * (1.0 - bend * (1.0 - (j + 0.5) / n))
            phis.append(phi)
            X, Z = pts[-1]
            pts.append((X + w * math.cos(phi), Z + w * math.sin(phi)))
        proj = []
        for X, Z in pts:
            sc = FLIP_CAM / (FLIP_CAM - Z)                    # ближе к зрителю — крупнее
            proj.append((sx + (X * comp if X < 0.0 else X) * sc, PAGE_H / 2.0 * sc))
        yc = y + PAGE_H / 2.0

        # тень от листа: на правой странице и на левой обложке. Перетекает плавно: раньше она в середине оборота
        # разом перескакивала налево на полной густоте, и обложка моргала тёмным
        tip = proj[-1][0]
        right = 1.0 - smooth01((ang - 0.35 * math.pi) / (0.3 * math.pi))     # справа тает
        left = smooth01((ang - 0.5 * math.pi) / (0.35 * math.pi))            # слева проступает от корешка наружу
        for weight, area, end in ((right, QRectF(sx, y, PAGE_W, PAGE_H), max(tip + 70, sx + 40)),
                                  (left, QRectF(sx - COVER_BACK, y, COVER_BACK, PAGE_H), min(tip - 30, sx - 30))):
            alpha = int(95 * math.sin(ang) * weight)
            if alpha > 0:
                g = QLinearGradient(sx, 0, end, 0)
                g.setColorAt(0.0, QColor(0, 0, 0, alpha))
                g.setColorAt(1.0, QColor(0, 0, 0, 0))
                p.fillRect(area, g)

        p.save()
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        for j in range(n):
            (xl, hl), (xr, hr) = proj[j], proj[j + 1]
            ov = 0.8 if j < n - 1 else 0.0                    # полоски чуть наезжают друг на друга, чтобы не было щелей
            quad = ((xl, yc - hl), (xr, yc - hr), (xr, yc + hr), (xl, yc + hl))
            p.setTransform(quad_xform(w, PAGE_H, quad))
            if phis[j] <= math.pi / 2:                        # видно лицо страницы
                p.drawPixmap(QRectF(0, 0, w + ov, PAGE_H), pm, QRectF(j * w * dpr, 0, (w + ov) * dpr, PAGE_H * dpr))
            else:                                             # перевалилась — видна оборотная сторона
                p.fillRect(QRectF(0, 0, w + ov, PAGE_H), back_color((j + 0.5) / n))
                p.setPen(QPen(QColor(120, 150, 185, 70), 1.0))
                xa, xb = max(0.0, 10.0 - j * w), min(w + ov, PAGE_W - 10.0 - j * w)
                if xb > xa:
                    for k in range(self.max_lines):           # линейки просвечивают с обратной стороны
                        yy = TOP + (k + 1) * self.step
                        p.drawLine(QPointF(xa, yy), QPointF(xb, yy))
            al = int(85 * math.sin(phis[j]) ** 1.2)           # чем круче наклон, тем темнее
            if al > 0:
                p.fillRect(QRectF(0, 0, w + ov, PAGE_H), QColor(0, 0, 0, al))
        p.restore()

    def _page(self, p, i, sx, y, xs=1.0, shade=0.0, live=False, rip=None):
        p.save()
        p.translate(sx, y)
        if xs != 1.0:
            p.scale(xs, 1.0)
        rect = QRectF(0, 0, PAGE_W, PAGE_H)
        if rip is None:
            p.setClipRect(rect)
        else:                                                 # вырванный лист: край рваный
            p.setClipPath(rip_path(rip))
        g = QLinearGradient(0, 0, PAGE_W, 0)
        g.setColorAt(0.0, QColor("#e2d9bb"))
        g.setColorAt(0.07, QColor("#f4eed8"))
        g.setColorAt(1.0, QColor("#f8f3e2"))
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(g)
        p.drawRoundedRect(rect, 3, 3)
        p.setPen(QPen(QColor(120, 150, 185, 150), 1.0))       # линейки
        for k in range(self.max_lines):
            yy = TOP + (k + 1) * self.step
            p.drawLine(QPointF(10, yy), QPointF(PAGE_W - 10, yy))
        p.setPen(QPen(QColor(190, 60, 55, 170), 1.2))         # поле
        p.drawLine(QPointF(MARGIN_X, 8), QPointF(MARGIN_X, PAGE_H - 8))
        pg = self.pages[i]
        torn = rip is None and self.is_torn(pg)
        if rip is None:
            if not torn:                                      # линия перфорации: за неё страницу вырывают
                here = live and i == self.cur
                pulse = 0.0
                if here and self.pulse is not None:
                    pulse = 0.5 - 0.5 * math.cos(min(1.0, self.pulse / PULSE_TIME) * 4.0 * math.pi)    # два мигания
                self._perforation(p, here and self.hot_zone == "tear", pulse)
        if torn:                                              # (все страницы вырваны — просто пустой лист)
            pass
        elif pg.mode == "list":
            self._items(p, pg, live and i == self.cur)
        else:
            box = self.box(i)
            p.setPen(INK)
            origin = QPointF(self.text_x, self.text_y)
            box.draw(p, origin)
            ed = self.editor
            if live and ed.edit == "t" and ed.caret_on and i == self.cur:
                self._caret(p, box, origin, ed.caret)

        if rip is None and i > 0 and self.is_torn(self.pages[i - 1]):
            p.setPen(QPen(QColor(110, 95, 70, 150), 1.0))     # прежнюю страницу вырвали: торчит её рваный корешок
            p.setBrush(QColor("#cfc5a2"))
            p.drawPath(stub_path(i - 1))
        p.setFont(self.num_font)
        p.setPen(QColor(95, 84, 62))
        no = self.page_no(i)
        if no:
            p.drawText(QRectF(0, PAGE_H - BOT + 8, PAGE_W, 24), Qt.AlignmentFlag.AlignCenter, str(no))
        if shade > 0.0:
            p.fillRect(rect, QColor(0, 0, 0, int(95 * shade)))
        p.restore()

    @staticmethod
    def _caret(p, box, origin, pos):
        cx, cy, ch = box.caret_xy(pos)
        p.setPen(QPen(INK, 1.3))
        p.drawLine(QPointF(origin.x() + cx, origin.y() + cy + 1), QPointF(origin.x() + cx, origin.y() + cy + ch - 1))

    @staticmethod
    def _perforation(p, hot, pulse):
        """Линия отрыва: ряд дырочек, как у настоящего отрывного листа, и затемнённая полоска, за которую тянут.
        hot — мышь над полоской (всё краснеет); pulse (0..1) — мигание после открытия блокнота."""
        k = 1.0 if hot else pulse
        tint = mix_rgba((110, 80, 45, 51), (179, 56, 44, 77), k)
        g = QLinearGradient(0, 0, TEAR_W, 0)
        g.setColorAt(0.0, tint)
        g.setColorAt(1.0, QColor(tint.red(), tint.green(), tint.blue(), 0))
        p.fillRect(QRectF(0, PERF_Y0, TEAR_W, PERF_Y1 - PERF_Y0), g)
        n = int((PERF_Y1 - PERF_Y0) // PERF_STEP) + 1
        r = 1.6 + 0.5 * k
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(255, 250, 240, 215))                # светлая «фаска» со стороны света: дырочки выглядят выбитыми
        for j in range(n):
            p.drawEllipse(QPointF(PERF_X + 1.2, PERF_Y0 + 1.2 + j * PERF_STEP), r - 0.2, r - 0.2)
        p.setBrush(mix_rgba((91, 70, 49, 205), (179, 56, 44, 255), k))
        for j in range(n):
            p.drawEllipse(QPointF(PERF_X, PERF_Y0 + j * PERF_STEP), r, r)
        pen = QPen(mix_rgba((107, 82, 51, 180), (179, 56, 44, 255), k), 1.4)      # ножнички над линией
        pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        p.setPen(pen)
        p.setBrush(Qt.BrushStyle.NoBrush)
        ox, oy = 1.0, 22.0
        p.drawEllipse(QPointF(ox + 3.5, oy + 11.0), 2.2, 2.2)
        p.drawEllipse(QPointF(ox + 9.5, oy + 11.0), 2.2, 2.2)
        p.drawLine(QPointF(ox + 4.8, oy + 9.2), QPointF(ox + 11.0, oy))
        p.drawLine(QPointF(ox + 8.2, oy + 9.2), QPointF(ox + 2.0, oy))

    def _items(self, p, pg, live):
        """Пункты чек-листа: квадратик слева, текст по линейке, сделанное зачёркнуто."""
        ed = self.editor
        start = 0
        for idx, it in enumerate(pg.items):
            box = self.item_box(it)
            n = self.item_lines(it)
            origin = QPointF(self.text_x, self.text_y + start * self.step)
            cb = QRectF(21, TOP + (start + 1) * self.step - 5 - BOX, BOX, BOX)
            p.setPen(QPen(QColor(70, 60, 50, 200), 1.4))
            p.setBrush(QColor(255, 255, 255, 110))
            p.drawRoundedRect(cb, 2, 2)
            if it.done:
                pen = QPen(QColor("#2e7d32"), 2.2)
                pen.setCapStyle(Qt.PenCapStyle.RoundCap)
                p.setPen(pen)
                p.drawLine(QPointF(cb.x() + 3, cb.y() + 7.5), QPointF(cb.x() + 6, cb.y() + 11))
                p.drawLine(QPointF(cb.x() + 6, cb.y() + 11), QPointF(cb.x() + 12, cb.y() + 3))
            p.setPen(INK_DONE if it.done else INK)
            box.draw(p, origin)
            if it.done:
                p.setPen(QPen(INK_DONE, 1.2))
                for k in range(box.lay.lineCount()):
                    ln = box.lay.lineAt(k)
                    yy = origin.y() + k * self.step + ln.ascent() * 0.62
                    p.drawLine(QPointF(origin.x(), yy), QPointF(origin.x() + ln.naturalTextWidth(), yy))
            if live and ed.edit == "i%d" % idx and ed.caret_on:
                self._caret(p, box, origin, ed.caret)
            start += n
        if live and start < self.max_lines:                   # свободная строка: подсказка «сюда можно добавить»
            base = TOP + (start + 1) * self.step - 5
            p.setPen(QPen(QColor(70, 60, 50, 90), 1.2, Qt.PenStyle.DashLine))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawRoundedRect(QRectF(21, base - BOX, BOX, BOX), 2, 2)
            p.setFont(self.num_font)
            p.setPen(QColor(70, 60, 50, 110))
            p.drawText(QPointF(self.text_x, base), "добавить пункт")

    def _left_stack(self, p, n):
        """Левая половина раскрытого блокнота (координаты: x растёт от корешка наружу): обложка загнута назад,
        на ней узкая стопка уже перевёрнутых страниц — торчит из-за корешка только краешек."""
        W = COVER_BACK
        self._cover(p, back=True)
        if n <= 0:
            return
        p.setPen(Qt.PenStyle.NoPen)
        for k in range(min(4, 1 + n // 8), 0, -1):            # торцы листов: чем больше перевёрнуто, тем толще стопка
            p.setBrush(PAPER_EDGE if k % 2 else QColor("#c9bf9a"))
            p.drawRoundedRect(QRectF(k * 1.4, k * 1.2, W, PAGE_H), 3, 3)
        g = QLinearGradient(0, 0, W, 0)
        g.setColorAt(0.0, back_color(0.0))
        g.setColorAt(0.12, back_color(0.12))
        g.setColorAt(1.0, back_color(1.0))
        p.setBrush(g)
        p.drawRoundedRect(QRectF(0, 0, W, PAGE_H), 3, 3)
        p.setPen(QPen(QColor(120, 150, 185, 70), 1.0))        # линейки просвечивают с обратной стороны (страница под углом — они сжаты)
        for k in range(self.max_lines):
            yy = TOP + (k + 1) * self.step
            p.drawLine(QPointF(2, yy), QPointF(W - 3, yy))
        fold = QLinearGradient(0, 0, 12, 0)                   # страницы изгибаются у корешка
        fold.setColorAt(0.0, QColor(60, 40, 20, 85))
        fold.setColorAt(1.0, QColor(60, 40, 20, 0))
        p.fillRect(QRectF(0, 0, 12, PAGE_H), fold)
        curl = QLinearGradient(W - 9, 0, W, 0)                # свободный край листа загибается и темнеет
        curl.setColorAt(0.0, QColor(90, 70, 40, 0))
        curl.setColorAt(1.0, QColor(90, 70, 40, 60))
        p.fillRect(QRectF(W - 9, 0, 9, PAGE_H), curl)

    def _cover(self, p, back):
        """Обложка в собственных координатах (масштаб по X делает флип): снаружи 0..PAGE_W x 0..PAGE_H,
        изнутри (загнутая назад) 0..COVER_BACK+7. Изнутри она чуть больше страниц, поэтому по краям стопки виден её кант."""
        if not back:
            rect = QRectF(0, 0, PAGE_W, PAGE_H)
            g = QLinearGradient(0, 0, PAGE_W, 0)
            g.setColorAt(0.0, QColor("#3a1c14"))
            g.setColorAt(0.3, QColor("#6a3526"))
            g.setColorAt(1.0, QColor("#4a2419"))
        else:
            cw = COVER_BACK + 7
            rect = QRectF(0, -7, cw, PAGE_H + 14)
            g = QLinearGradient(0, 0, cw, 0)                  # у сгиба темнее, дальше обложка уходит назад и снова светлеет
            g.setColorAt(0.0, QColor("#47382b"))
            g.setColorAt(0.2, QColor("#7a6650"))
            g.setColorAt(0.55, QColor("#6d5a47"))
            g.setColorAt(1.0, QColor("#5a4838"))
        p.setPen(QPen(QColor("#22100b"), 1.5))
        p.setBrush(g)
        p.drawRoundedRect(rect, 5, 5)
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(QColor(225, 195, 145, 150), 1.2, Qt.PenStyle.DashLine))      # строчка
        p.drawRoundedRect(rect.adjusted(9, 9, -9, -9), 3, 3)
        if back:
            p.setPen(QPen(QColor(255, 235, 200, 55), 1.2))    # блик на сгибе обложки
            p.drawLine(QPointF(6, -2), QPointF(6, PAGE_H + 2))
            return
        p.fillRect(QRectF(0, 0, 24, PAGE_H), QColor(0, 0, 0, 70))                  # корешок
        p.fillRect(QRectF(0, PAGE_H - 120, PAGE_W, 14), QColor("#14100f"))         # резинка
        plate = QRectF(PAGE_W / 2 - 80 + 12, 130, 160, 70)                         # табличка
        p.setPen(QPen(QColor("#2a1a10"), 1.2))
        p.setBrush(QColor("#e9dcb4"))
        p.drawRoundedRect(plate, 3, 3)
        p.setFont(self.title_font)
        p.setPen(QColor("#3a2414"))
        p.drawText(plate, Qt.AlignmentFlag.AlignCenter, "ЗАПИСКИ")

    def _ui(self, p, sx, y, flaps=True):
        # режим страницы, булавка и крестик
        for name, dx in (("mode", 94), ("pin", 64), ("close", 34)):      # под мышью — кнопка подсвечивается
            if self.hot_zone == name:
                p.setPen(Qt.PenStyle.NoPen)
                p.setBrush(QColor(70, 60, 50, 33))
                p.drawRoundedRect(QRectF(sx + PAGE_W - dx, y + 10, BTN, BTN), 6, 6)
        pen = QPen(QColor(70, 60, 50, 210), 2.0)
        pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        self._mode_btn(p, QRectF(sx + PAGE_W - 94, y + 10, BTN, BTN), self.pages[self.cur].mode == "list")
        p.setPen(pen)
        p.setBrush(Qt.BrushStyle.NoBrush)
        c = QRectF(sx + PAGE_W - 64, y + 10, BTN, BTN).center()
        p.setBrush(QColor("#c62828") if self.pinned else QColor(0, 0, 0, 0))
        p.drawEllipse(QPointF(c.x(), c.y() - 3), 6.0, 6.0)
        p.drawLine(QPointF(c.x(), c.y() + 3), QPointF(c.x(), c.y() + 10))
        c = QRectF(sx + PAGE_W - 34, y + 10, BTN, BTN).center()
        p.drawLine(QPointF(c.x() - 5, c.y() - 5), QPointF(c.x() + 5, c.y() + 5))
        p.drawLine(QPointF(c.x() - 5, c.y() + 5), QPointF(c.x() + 5, c.y() - 5))
        # загнутые уголки: куда листать
        p.setPen(QPen(QColor(120, 100, 70, 160), 1.0))
        flap = QColor("#fffbea")
        if flaps and self.has_next():
            x1, y1 = sx + PAGE_W, y + PAGE_H
            self._flap(p, flap, x1 - 30, y1, x1, y1 - 30, x1 - 30, y1 - 30)
        if flaps and self.has_prev():
            x1, y1 = sx, y + PAGE_H
            self._flap(p, flap, x1 + 30, y1, x1, y1 - 30, x1 + 30, y1 - 30)
        if flaps and self.hot_zone == "tear":
            self._tear_chip(p, sx, y)

    def _tear_chip(self, p, sx, y):
        """Подсказка у верха страницы, пока мышь на полоске отрыва."""
        text = "потяни, чтобы вырвать"
        f = QFont(self.num_font)
        f.setItalic(False)
        f.setPointSize(9)
        p.save()
        p.setFont(f)
        r = QRectF(sx + 24, y + 12, QFontMetrics(f).horizontalAdvance(text) + 20, 22)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(58, 42, 28, 235))
        p.drawRoundedRect(r, 11, 11)
        p.setPen(QColor("#fbf3dc"))
        p.drawText(r, Qt.AlignmentFlag.AlignCenter, text)
        p.restore()

    @staticmethod
    def _mode_btn(p, mb, lst):
        """Кнопка «текст / чек-лист» (галочка в квадратике); у чек-листа подсвечена."""
        if lst:
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(46, 125, 50, 55))
            p.drawRoundedRect(mb, 4, 4)
        pen = QPen(QColor(70, 60, 50, 210), 2.0)
        pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        p.setPen(pen)
        p.setBrush(Qt.BrushStyle.NoBrush)
        c = mb.center()
        p.drawRoundedRect(QRectF(c.x() - 6, c.y() - 6, 12, 12), 2, 2)
        p.drawLine(QPointF(c.x() - 3, c.y()), QPointF(c.x() - 0.5, c.y() + 3))
        p.drawLine(QPointF(c.x() - 0.5, c.y() + 3), QPointF(c.x() + 3.5, c.y() - 3))

    @staticmethod
    def _flap(p, color, ax, ay, bx, by, cx, cy):
        path = QPainterPath()
        path.moveTo(ax, ay)
        path.lineTo(bx, by)
        path.lineTo(cx, cy)
        path.closeSubpath()
        p.setBrush(color)
        p.drawPath(path)

    # ------------------------------------------------------------------ события (их присылает BoardView)
    def _set_hot(self, z):
        """Запоминаем, над чем мышь, и просим перерисовать: от этого зависит подсветка полоски отрыва и кнопок."""
        if z != self.hot_zone:
            self.hot_zone = z
            self.dirty_area()

    def _set_cursor(self, shape):
        if shape == self._cursor:
            return
        self._cursor = shape
        vp = self.view.viewport()
        if shape is None:
            vp.unsetCursor()
        else:
            vp.setCursor(shape)

    def mouse_press(self, e):
        if e.button() != Qt.MouseButton.LeftButton or not self.layout():
            return False
        pos = e.position()
        z = self.zone(pos)
        if z is None:
            if self.tt == 1.0 and not self.pinned:
                self.close()                                  # кликнули по доске — блокнот убирается (закреплённый остаётся)
            return False
        self.pressed = True
        if self.tt == 1.0 and not self.is_open():             # ещё открывается — просто не пускаем клик на доску
            return True
        if z in ("peek", "drag", "left"):
            self.drag = [pos, self.rx, self.y, False]
            self.left_press = z == "left"
        elif z == "close":
            self.close()
        elif z == "pin":
            self.pinned = not self.pinned
            self.dirty_area()
        elif z == "mode":
            self.toggle_mode()
        elif z == "next":
            self.flip_by(1)
        elif z == "prev":
            self.flip_by(-1)
        elif z == "tear" and self.flip is None:
            self.tear_start = pos
        elif z in ("text", "check", "add") and self.flip is None:
            self._click_page(pos)
        return True

    def _click_page(self, pos):
        pg = self.page()
        px, py = pos.x() - (self.ox() + self.text_x), pos.y() - (self.y + self.text_y)
        if pg.mode == "text":
            self.editor.begin_edit("t", self.box(self.cur).pos_at(px, py))
            return
        h = self.list_hit(pos)
        if h is None:
            return
        if h[0] == "check":
            self.toggle_done(h[1])
        elif h[0] == "add":
            n = len(pg.items)
            if self.insert_item(n, ""):
                self.editor.begin_edit("i%d" % n, 0)
        else:
            self.editor.begin_edit("i%d" % h[1], self.item_box(pg.items[h[1]]).pos_at(px, py - h[2] * self.step))

    def _drive(self, card, kind, e):
        """Пока лист тянут из блокнота, карточку ведём сами: шлём ей те же события, что слала бы сцена."""
        if card.scene() is None:
            self.tearing = None
            return
        sp = self.view.mapToScene(e.position().toPoint())
        move = kind == "move"
        ev = QGraphicsSceneMouseEvent(QEvent.Type.GraphicsSceneMouseMove if move
                                      else QEvent.Type.GraphicsSceneMouseRelease)
        ev.setScenePos(sp)
        ev.setPos(card.mapFromScene(sp))
        ev.setButton(Qt.MouseButton.LeftButton)
        ev.setButtons(Qt.MouseButton.LeftButton if move else Qt.MouseButton.NoButton)
        if move:
            card.mouseMoveEvent(ev)
        else:
            card.mouseReleaseEvent(ev)

    def tear_out(self, pos):
        """Страницу потянули за левый край: она отрывается и становится карточкой на доске, прямо в руке."""
        sc = self.view.scene()
        slot = self.cur
        pg = self.pages[slot]
        if self.is_torn(pg):
            return
        if sc.editing is self.editor:
            sc.end_edit()
        self.prune_empty(slot)
        card = PageCard(pg, slot)
        card.owner = self
        stub = Page()
        stub.card = card
        self.pages[slot] = stub                               # в блокноте остаётся обрывок
        self._boxes.pop(slot, None)
        grab = QPointF(pos.x() - self.ox(), pos.y() - self.y)    # за какое место страницы схватили
        sp = self.view.mapToScene(pos.toPoint())
        sc.add_card(card, sp - grab + QPointF(PAGE_W / 2.0, PAGE_H / 2.0))
        self.cur = self.nearest_open(slot)                    # вырванной в блокноте больше нет: открыта следующая
        card.start_drag(sp)
        self.tearing = card
        self.dirty_area()

    def card_moved(self, card):
        """Вырванный лист тащат: над блокнотом подсвечиваем, что его можно вернуть."""
        self._sync_lift()
        hot = (card.slot is not None and self.pages[card.slot].card is card
               and self.zone(QPointF(self.view.viewport().mapFromGlobal(QCursor.pos()))) is not None)
        if hot != self.drop_hot:
            self.drop_hot = hot
            self.dirty_area()

    def card_released(self, card):
        hot, self.drop_hot = self.drop_hot, False
        returned = hot and self.return_page(card)
        if not returned and card in self.fg:
            self.fg.remove(card)                              # осталась на доске — теперь она под блокнотом, как все карточки
        self._sync_lift()
        self.dirty_area()

    def return_page(self, card):
        """Вырванный лист возвращается на своё место в блокноте."""
        sc = self.view.scene()
        slot = card.slot
        if slot is None or self.pages[slot].card is not card:
            return False
        if card.threads or card.clips:                        # нитки и скрепки в блокнот не уходят — не теряем молча
            self.show_toast("Сними с листа нитки и скрепки")
            return False
        if sc.editing is card:
            sc.end_edit()
        card.nb.prune_empty()
        pg = card.page
        pg.card = None
        self.pages[slot] = pg
        self._boxes.pop(slot, None)
        card.owner = None
        sc.remove_card(card, animate=True)
        if self.is_open():
            self.flip_to(slot)                                # показываем, куда лёг лист
        else:
            self.cur = slot
        sc.mark_dirty()
        self.dirty_area()
        return True

    def mouse_move(self, e):
        if not self.layout():
            return False
        pos = e.position()
        if self.tearing is not None:
            self._drive(self.tearing, "move", e)
            return True
        if self.tear_start is not None:
            if (pos - self.tear_start).manhattanLength() > 10:
                self.tear_start = None
                self.pressed = False
                self._set_hot(None)
                self.tear_out(pos)                            # дальше лист ведут движения мыши
            return True
        d = self.drag
        if d is not None:
            if not d[3] and (pos - d[0]).manhattanLength() > 4:
                d[3] = True
            if d[3]:
                if self.tt == 1.0:                            # открытый двигаем во все стороны, торчащий — только вверх-вниз
                    self.rx = d[1] - (pos.x() - d[0].x())
                self.y = d[2] + pos.y() - d[0].y()
                self.layout()
                self.dirty_area()
            return True
        z = self.zone(pos)
        self.hover_any = z is not None
        # подсвечиваем только когда мышь просто гуляет: с зажатой кнопкой на доске что-то тащат (чужую карточку)
        self._set_hot(z if e.buttons() == Qt.MouseButton.NoButton else None)
        shapes = {"peek": Qt.CursorShape.PointingHandCursor, "close": Qt.CursorShape.PointingHandCursor,
                  "pin": Qt.CursorShape.PointingHandCursor, "next": Qt.CursorShape.PointingHandCursor,
                  "prev": Qt.CursorShape.PointingHandCursor, "text": Qt.CursorShape.IBeamCursor,
                  "mode": Qt.CursorShape.PointingHandCursor, "check": Qt.CursorShape.PointingHandCursor,
                  "add": Qt.CursorShape.PointingHandCursor,
                  "drag": Qt.CursorShape.OpenHandCursor, "tear": Qt.CursorShape.OpenHandCursor,
                  "left": (Qt.CursorShape.PointingHandCursor if self.has_prev() else Qt.CursorShape.OpenHandCursor),
                  "page": Qt.CursorShape.ArrowCursor}
        self._set_cursor(shapes.get(z))
        # над блокнотом доске наводиться не на что; но если тянут карточку — не мешаем
        return z is not None and e.buttons() == Qt.MouseButton.NoButton

    def mouse_release(self, e):
        if self.tearing is not None and e.button() == Qt.MouseButton.LeftButton:
            card, self.tearing = self.tearing, None
            self._drive(card, "release", e)
            return True
        if e.button() != Qt.MouseButton.LeftButton or not self.pressed:
            return False
        self.pressed = False
        self.tear_start = None
        d, self.drag = self.drag, None
        if d is not None and not d[3]:
            if self.tt == 0.0:
                self.open()                                   # просто щёлкнули по торчащему блокноту
            elif self.left_press and self.is_open() and self.has_prev():
                self.flip_by(-1)                              # щёлкнули по левой половине — лист возвращается обратно
        self.left_press = False
        return True

    def wheel(self, e):
        if not self.is_open() or self.zone(e.position()) is None:
            return False
        dy = e.angleDelta().y()
        if dy:
            self.flip_by(-1 if dy > 0 else 1)
        return True

    def key_press(self, e):
        K = Qt.Key
        if e.key() == K.Key_Delete and self.hover_any:        # под блокнотом карточку не трогаем
            return True
        if self.is_open() and e.key() in (K.Key_PageUp, K.Key_PageDown):
            self.flip_by(-1 if e.key() == K.Key_PageUp else 1)
            return True
        return False

    def resize(self):
        if self.layout():
            self.dirty_area()

    def leave(self):
        self.hover_any = False
        self._set_hot(None)
        self._set_cursor(None)

    # ------------------------------------------------------------------ сохранение
    def save(self, data):
        pages = {str(i): self._pack(pg) for i, pg in enumerate(self.pages)
                 if not self.is_torn(pg) and (pg.mode == "list" or pg.text.strip())}      # вырванные лежат на доске
        data["notebook"] = {"version": 1, "cur": self.cur, "pinned": self.pinned,
                            "open": bool(self.pinned and self.tt == 1.0),
                            "rx": self.rx, "y": self.y, "pages": pages}

    @staticmethod
    def _pack(pg):
        if pg.mode == "list":
            return {"mode": "list", "items": [{"t": it.text, "d": 1 if it.done else 0} for it in pg.items]}
        return {"text": pg.text}

    @staticmethod
    def _unpack(v):
        pg = Page()
        if isinstance(v, str):                                # так лежали страницы на первом этапе
            pg.text = v[:MAX_PAGE_CHARS]
        elif isinstance(v, dict):
            if v.get("mode") == "list":
                pg.mode = "list"
                for d in (v.get("items") or [])[:60]:
                    if isinstance(d, dict) and isinstance(d.get("t"), str):
                        pg.items.append(Item(d["t"][:ITEM_MAX], bool(d.get("d"))))
            elif isinstance(v.get("text"), str):
                pg.text = v["text"][:MAX_PAGE_CHARS]
        return pg

    def load(self, data):
        sc = self.view.scene()
        if sc.editing is self.editor:
            sc.end_edit()
        d = data.get("notebook") if isinstance(data, dict) else None
        d = d if isinstance(d, dict) else {}
        self.pages = [Page() for _ in range(PAGES)]
        pages = d.get("pages")
        if isinstance(pages, dict):
            for k, v in pages.items():
                try:
                    i = int(k)
                except (TypeError, ValueError):
                    continue
                if 0 <= i < PAGES:
                    self.pages[i] = self._unpack(v)
        self._boxes.clear()
        try:
            self.cur = max(0, min(PAGES - 1, int(d.get("cur", 0))))
        except (TypeError, ValueError):
            self.cur = 0
        self.pinned = bool(d.get("pinned", False))
        for name in ("rx", "y"):
            v = d.get(name)
            setattr(self, name, float(v) if isinstance(v, (int, float)) else None)
        self.t = self.tt = 1.0 if (self.pinned and d.get("open")) else 0.0
        self.flip = self.drag = self.tearing = self.tear_start = None
        self.pressed = self.drop_hot = False
        self.hot_zone = self.pulse = None
        self.fg = []
        self._sync_lift()                                    # вернуть сцене всё, что рисовали сами
        for c in list(sc.cards):                              # вырванные листы — карточки доски: привязываем к местам
            if isinstance(c, PageCard):
                c.owner = self
                if c.slot is not None and self.pages[c.slot].card is None:
                    self.pages[c.slot].card = c
                else:
                    c.slot = None                             # лишний лист: вернуть его некуда
        self.cur = self.nearest_open(self.cur)
        self.dirty_area()

    def reset(self):
        self.load({})


class SoloPage(Notebook):
    """Хозяин страницы, когда она вырвана и лежит на доске карточкой: те же правила правки и рисования,
    только страница одна и блокнота с обложкой нет."""

    def __init__(self, view, page, card):
        self.view = view
        self.pages = [page]
        self.cur = 0
        self.rejected = False
        self._boxes = {}
        self.card = card
        self.editor = card
        self._init_style()

    def dirty_area(self):
        self.card.update()

    def page_no(self, i):
        s = self.card.slot
        return 0 if s is None else s + 1

    def is_torn(self, pg):
        return False


class PageCard(PageEditMixin, Card):
    """Страница, вырванная из блокнота. Обычная карточка доски: таскается, цепляется нитками и скрепками,
    а если перетащить её обратно на блокнот — ложится на своё место."""
    kind = "page"

    def __init__(self, page, slot):
        super().__init__(PAGE_W, PAGE_H)
        self.shadow = PageShadow(self)                        # тень слева короче: из-под рваного края не торчит
        self.page, self.slot = page, slot
        self.owner = None                                     # блокнот, из которого вырвана (ставит сам блокнот)
        self.nb = SoloPage(_VIEW, page, self)
        self._ed_init()

    def search_text(self):
        pg = self.page
        return pg.text if pg.mode == "text" else " ".join(it.text for it in pg.items)

    # --- поля ввода (см. InlineText): одно на весь текст или по одному на пункт ---
    def _span(self, k):
        """(первая строка, сколько строк) занимает поле k на странице."""
        nb = self.nb
        if k == "t":
            return 0, nb.max_lines
        n = nb.item_index(k)
        start = 0
        for j, it in enumerate(self.page.items):
            lines = nb.item_lines(it)
            if j == n:
                return start, lines
            start += lines
        return start, 1

    def ed_rect(self, k):
        start, lines = self._span(k)
        return QRectF(self.nb.text_x - 6, TOP + start * self.nb.step, self.nb.text_w + 12, lines * self.nb.step)

    def ed_origin(self, k):
        start, _ = self._span(k)
        return QPointF(self.nb.text_x, self.nb.text_y + start * self.nb.step)

    def ed_required(self):
        return False                                          # пустая страница — тоже страница

    def ed_relayout(self):
        self.update()

    def ed_finish(self):
        self.nb.prune_empty()

    # --- мышь ---
    def _mode_rect(self):
        return QRectF(PAGE_W - 34, 10, BTN, BTN)

    _shot = None                                              # (масштаб, картинка листа) на время качания

    def mousePressEvent(self, e):
        self._shot = None
        if e.button() == Qt.MouseButton.LeftButton and not self.falling:
            pt = e.pos()
            if self._mode_rect().contains(pt):                # кнопка «текст / чек-лист»
                self.nb.toggle_mode()
                e.accept()
                return
            if self.page.mode == "list":
                h = self.nb.list_hit_local(pt.x(), pt.y())
                if h is not None and h[0] == "check":         # квадратик пункта
                    self.nb.toggle_done(h[1])
                    e.accept()
                    return
                if h is not None and h[0] == "add":           # «добавить пункт»
                    n = len(self.page.items)
                    if self.nb.insert_item(n, ""):
                        self.begin_edit("i%d" % n, 0)
                    e.accept()
                    return
        super().mousePressEvent(e)
        if self.dragging and self.owner is not None:
            self.owner.fg_add(self)                           # пока тащат — лист поверх блокнота

    def mouseDoubleClickEvent(self, e):
        if (e.button() == Qt.MouseButton.LeftButton and not self.falling
                and self.page.mode == "list" and not self.page.items):
            if self.nb.insert_item(0, ""):                    # в пустом списке печатать не во что — заводим первый пункт
                self.begin_edit("i0", 0)
            e.accept()
            return
        super().mouseDoubleClickEvent(e)

    def start_drag(self, sp):
        """Лист вырвали из блокнота прямо в руку: то же, что нажать на него мышью, только мимо кнопок."""
        ev = QGraphicsSceneMouseEvent(QEvent.Type.GraphicsSceneMousePress)
        ev.setScenePos(sp)
        ev.setPos(self.mapFromScene(sp))
        ev.setButton(Qt.MouseButton.LeftButton)
        ev.setButtons(Qt.MouseButton.LeftButton)
        super().mousePressEvent(ev)
        if self.owner is not None:
            self.owner.fg_add(self)

    def mouseMoveEvent(self, e):
        super().mouseMoveEvent(e)
        if self.dragging and self.owner is not None:
            self.owner.card_moved(self)                       # над блокнотом — подсветка

    def mouseReleaseEvent(self, e):
        was = self.dragging
        super().mouseReleaseEvent(e)
        if was and self.owner is not None:
            self.owner.card_released(self)                    # отпустили над блокнотом — лист возвращается

    # --- рисование и сохранение ---
    def paint(self, p, option, widget=None):
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        if self.timer.isActive() and not self.editing_on:
            self._paint_shot(p)                               # в движении — снимок: буквы и линейки не дрожат
        else:
            self._shot = None
            self._paint_sheet(p)
        draw_pin(p, self.w / 2, PIN_Y, self.pin_hot or self.pin_snap, self.pin_glow())
        self.paint_dim(p)

    def _paint_sheet(self, p):
        self.nb._page(p, 0, 0.0, 0.0, live=True, rip=self.slot if self.slot is not None else 0)
        self.nb._mode_btn(p, self._mode_rect(), self.page.mode == "list")

    def _paint_shot(self, p):
        pad = 16
        view = self.owner.view if self.owner is not None else None
        k = view.devicePixelRatioF() * view.transform().m11() * 1.04 if view is not None else 2.0
        k = round(max(0.5, min(3.0, k)), 2)
        if self._shot is None or self._shot[0] != k:
            pm = QPixmap(math.ceil((self.w + 2 * pad) * k), math.ceil((self.h + 2 * pad) * k))
            pm.fill(Qt.GlobalColor.transparent)
            q = QPainter(pm)
            q.setRenderHint(QPainter.RenderHint.Antialiasing)
            q.scale(k, k)
            q.translate(pad, pad)
            self._paint_sheet(q)
            q.end()
            self._shot = (k, pm)
        pm = self._shot[1]
        p.save()
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        p.drawPixmap(QRectF(-pad, -pad, pm.width() / k, pm.height() / k), pm, QRectF(pm.rect()))
        p.restore()

    def to_dict(self):
        d = super().to_dict()
        d.update(Notebook._pack(self.page))
        d.update(type="page", slot=self.slot)
        return d

    @classmethod
    def from_dict(cls, d):
        slot = d.get("slot")
        slot = slot if isinstance(slot, int) and 0 <= slot < PAGES else None
        return cls(Notebook._unpack(d), slot)


def create(view):
    global _VIEW
    _VIEW = view
    _board.CARD_FACTORIES["page"] = lambda d, folder: PageCard.from_dict(d)     # так доска узнаёт вырванные листы при загрузке
    return Notebook(view)
