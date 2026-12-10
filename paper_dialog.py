import math

from PySide6.QtCore import QElapsedTimer, QPoint, QPointF, QRectF, Qt, QTimer
from PySide6.QtGui import (QColor, QFont, QFontMetrics, QGuiApplication, QKeySequence, QLinearGradient, QPainter, QPen,
                           QPixmap, QRadialGradient, QRegion)
from PySide6.QtWidgets import QDialog, QLineEdit, QWidget

def clipboard_has_files():
    """В буфере файлы, скопированные в проводнике? (Qt отдаёт их ещё и «текстом», как список путей.)"""
    mime = QGuiApplication.clipboard().mimeData()
    return mime is not None and any(u.isLocalFile() for u in mime.urls())


def clipboard_text():
    """Текст из буфера для вставки в поле. Пути скопированных файлов в поля не вставляем."""
    return "" if clipboard_has_files() else QGuiApplication.clipboard().text()


class PlainPasteEdit(QLineEdit):
    """QLineEdit, который по Ctrl+V не вставляет пути скопированных файлов."""

    def keyPressEvent(self, e):
        if e.matches(QKeySequence.StandardKey.Paste) and clipboard_has_files():
            e.accept()
            return
        super().keyPressEvent(e)


INK = QColor("#2a2118")          # те же цвета, что у досье
LAB = QColor("#8d3a2b")
RED = QColor("#b32d24")
AMBER = QColor(150, 92, 18)
TEXT_FLAGS = (Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignTop.value
              | Qt.TextFlag.TextWordWrap.value)
LEFT_MID = Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignVCenter.value
CENTER = Qt.AlignmentFlag.AlignHCenter.value | Qt.AlignmentFlag.AlignVCenter.value
SHAKE_TIME = 0.32
ENTER_TIME = 0.42                # плавное появление бланка, с

_fonts = {}


def setup(hand, marker):
    """hand(size), marker(size) -> QFont: рукописный и маркерный шрифты доски."""
    _fonts["hand"], _fonts["marker"] = hand, marker


def _hand(size):
    f = _fonts.get("hand")
    if f is not None:
        return f(size)
    q = QFont()
    q.setFamilies(["Ink Free", "Segoe Print", "Comic Sans MS"])
    q.setPointSize(size)
    return q


def _marker(size):
    f = _fonts.get("marker")
    if f is not None:
        return f(size)
    q = _hand(size)
    q.setBold(True)
    return q


def _clamp(x):
    return max(0.0, min(1.0, x))


class PaperDialog(QDialog):
    W = 460                      # ширина бланка
    M = 30                       # поля

    def __init__(self, parent, title, body="", field=None, buttons=(("Ок", "ok"),), cancel=None, check=None,
                 allow_empty=False, warn_ok=None):
        super().__init__(parent)
        self.setWindowFlags(Qt.WindowType.Dialog | Qt.WindowType.FramelessWindowHint)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setMouseTracking(True)
        self.title, self.body, self.field = title, body or "", field
        self.buttons = [list(b) for b in buttons]            # [подпись, ключ]; первая — главная, стоит справа
        self._ok0 = self.buttons[0][0]
        self.cancel = cancel if cancel is not None else self.buttons[-1][1]
        self.check, self.allow_empty, self.warn_ok = check, allow_empty, warn_ok
        self.key, self.value = self.cancel, None             # что вернёт exec: нажатая кнопка и текст
        self._note = None                                    # (уровень, текст) под строкой ввода
        self._tried = False                                  # уже пытались нажать «ok»
        self._hover, self._down, self._kfocus = None, False, 0
        self._shake_at = -10.0
        self._last_accept = -10.0
        self._rects, self._card, self._H = [], QRectF(), 0
        self.edit = None
        self._entering = True                                # идёт анимация появления
        self._edit_shot = None                               # снимок строки ввода, пока бланк в движении
        win = parent.window() if parent is not None else None
        if win is not None:
            self.setGeometry(win.geometry())                 # на всё окно: доска вокруг бланка затемняется
        else:
            self.resize(1280, 800)
        if field is not None:
            self.edit = PlainPasteEdit(self)
            self.edit.setFont(_hand(16))
            self.edit.setFrame(False)
            self.edit.setText(str(field.get("text", "")))
            self.edit.setMaxLength(max(int(field.get("max", 60)), len(self.edit.text())))
            self.edit.setStyleSheet(
                "QLineEdit { background: transparent; border: none; color: #2a2118;"
                " selection-background-color: rgba(190, 140, 50, 150); selection-color: #2a2118; }")
            self.edit.textChanged.connect(self._text_changed)
        self._clock = QElapsedTimer()
        self._clock.start()
        self._timer = QTimer(self)
        self._timer.setTimerType(Qt.TimerType.PreciseTimer)  # обычный таймер даёт неровные кадры
        self._timer.setInterval(8)
        self._timer.timeout.connect(self._tick)
        self._timer.start()
        self._layout()
        self._refresh_note()

    # ------------------------------------------------------------------ раскладка
    def _age(self):
        return self._clock.elapsed() / 1000.0

    def _layout(self):
        W, M = self.W, self.M
        y = 50                                               # под булавкой
        self._title_y = y
        y += QFontMetrics(_marker(15)).height() + 12
        self._body_y, self._body_h = y, 0
        if self.body:
            r = QFontMetrics(_hand(13)).boundingRect(0, 0, W - 2 * M, 10000, TEXT_FLAGS, self.body)
            self._body_h = r.height() + 4
            y += self._body_h + 8
        self._label_y = self._field_y = self._note_y = 0
        if self.field is not None:
            if self.field.get("label"):
                self._label_y = y
                y += QFontMetrics(_hand(11)).height() + 2
            self._field_y = y
            y += 34
            self._note_y = y + 4
            y += 28
        y += 10
        self._btn_y = y
        y += 40 + 26
        self._H = y
        self._place()

    def _place(self):
        """Бланк по центру окна (с учётом дрожи), строка ввода и кнопки — на нём."""
        W, M = self.W, self.M
        dx = 0.0
        t = self._age() - self._shake_at
        if 0.0 <= t < SHAKE_TIME:
            dx = math.sin(t * 70.0) * 9.0 * (1.0 - t / SHAKE_TIME)
        c = self.rect().center()
        card = QRectF(c.x() - W / 2.0 + dx, c.y() - self._H / 2.0 - 20.0, float(W), float(self._H))
        self._card = card
        if self.edit is not None:
            # пока бланк летит, сама строка спрятана за краем окна (фокус и набор работают), а рисуется её снимок
            x = -2 * W if self._entering else int(card.left() + M)
            self.edit.setGeometry(x, int(card.top() + self._field_y), W - 2 * M, 34)
        fm = QFontMetrics(_marker(11))
        x = card.right() - M
        self._rects = []
        for label, _key in self.buttons:                     # главная кнопка — крайняя справа
            w = fm.horizontalAdvance(label) + 40
            x -= w
            self._rects.append(QRectF(x, card.top() + self._btn_y, w, 36))
            x -= 12

    # ------------------------------------------------------------------ состояние
    def _text_changed(self, _t):
        self._refresh_note()

    def _refresh_note(self):
        note = None
        if self.edit is not None and self.check is not None:
            try:
                note = self.check(self.edit.text())
            except Exception:
                note = None
        if note is not None and note[0] == "err" and not self._tried and not self.edit.text().strip():
            note = None                                      # пустую строку не ругаем, пока не нажали «ок»
        self._note = note
        want = self.warn_ok if (note is not None and note[0] == "warn" and self.warn_ok) else self._ok0
        self.buttons[0][0] = want
        self._place()
        self.update()

    def _tick(self):
        age = self._age()
        shaking = 0.0 <= age - self._shake_at < SHAKE_TIME
        landed = self._entering and age >= ENTER_TIME
        if landed:
            self._entering, self._edit_shot = False, None
        elif self._entering:
            self._shoot_edit()
        if shaking or landed:
            self._place()
        self.update()
        if not self._entering and not shaking:
            self._timer.stop()                               # анимации кончились — таймер спит

    def _shoot_edit(self):
        if self.edit is None:
            return
        ratio = self.devicePixelRatioF()
        shot = QPixmap(self.edit.size() * ratio)
        shot.setDevicePixelRatio(ratio)
        shot.fill(Qt.GlobalColor.transparent)
        self.edit.render(shot, QPoint(), QRegion(), QWidget.RenderFlag.DrawChildren)
        self._edit_shot = shot

    def _pose(self):
        """Положение бланка: (прозрачность, остаток пути 1..0). Одна кривая без рывков и отскоков."""
        age = self._age()
        left = (1.0 - _clamp(age / ENTER_TIME)) ** 4
        fade = 1.0 - (1.0 - _clamp(age / (ENTER_TIME * 0.6))) ** 2
        return fade, left

    def _shake(self):
        self._shake_at = self._age()
        self._timer.start()

    def _finish(self, key, value=None):
        self.key, self.value = key, value
        self._timer.stop()
        self.done(0 if key == self.cancel else 1)

    def reject(self):                                        # Alt+F4 и прочее закрытие
        self._finish(self.cancel, None)

    def _activate(self, i):
        key = self.buttons[i][1]
        if self.edit is not None and key != self.cancel:
            text = self.edit.text()
            self._tried = True
            self._refresh_note()
            bad = (not self.allow_empty and not text.strip()) or (self._note is not None and self._note[0] == "err")
            if bad:
                if self._note is None:
                    self._note = ("err", str(self.field.get("empty", "Нужно что-нибудь написать")))
                self._shake()
                self.update()
                return
            self._finish(key, text)
        else:
            self._finish(key, None)

    def _accept_default(self):
        now = self._age()
        if now - self._last_accept < 0.05:                   # Enter мог прийти и от строки, и от окна
            return
        self._last_accept = now
        self._activate(0 if self.edit is not None else self._kfocus)

    # ------------------------------------------------------------------ события
    def showEvent(self, e):
        super().showEvent(e)
        self._clock.restart()                                # отсчёт анимации — с момента показа
        self._timer.start()
        self.activateWindow()
        if self.edit is not None:
            self.edit.setFocus()
            self.edit.selectAll()

    def keyPressEvent(self, e):
        K = Qt.Key
        k = e.key()
        if k == K.Key_Escape:
            self._finish(self.cancel, None)
        elif k in (K.Key_Return, K.Key_Enter):
            self._accept_default()
        elif self.edit is None and k in (K.Key_Left, K.Key_Right, K.Key_Tab, K.Key_Backtab):
            step = 1 if k in (K.Key_Right, K.Key_Tab) else -1
            self._kfocus = (self._kfocus - step) % len(self.buttons)   # главная кнопка справа: вправо — к ней
            self.update()
        else:
            super().keyPressEvent(e)

    def _btn_at(self, pos):
        for i, r in enumerate(self._rects):
            if r.contains(pos):
                return i
        return None

    def mouseMoveEvent(self, e):
        h = self._btn_at(e.position())
        if h != self._hover:
            self._hover = h
            self.setCursor(Qt.CursorShape.PointingHandCursor if h is not None else Qt.CursorShape.ArrowCursor)
            self.update()

    def mousePressEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton:
            self._down = self._btn_at(e.position()) is not None
            self.update()

    def mouseReleaseEvent(self, e):
        i = self._btn_at(e.position())
        was, self._down = self._down, False
        if was and i is not None and e.button() == Qt.MouseButton.LeftButton:
            self._activate(i)
        self.update()

    # ------------------------------------------------------------------ рисование
    def paintEvent(self, _e):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        age = self._age()
        dim = 1.0 - (1.0 - _clamp(age / 0.3)) ** 2
        p.fillRect(self.rect(), QColor(0, 0, 0, int(150 * dim)))      # доска вокруг темнеет
        card = self._card
        if not self._entering:
            self._paint_card(p, card, age)
            p.end()
            return
        # в движении бланк рисуется целиком в картинку и двигается она: буквы не дрожат на каждом кадре
        area = card.adjusted(-30, -30, 30, 30).toAlignedRect()
        ratio = self.devicePixelRatioF()
        sheet = QPixmap(area.size() * ratio)
        sheet.setDevicePixelRatio(ratio)
        sheet.fill(Qt.GlobalColor.transparent)
        q = QPainter(sheet)
        q.setRenderHint(QPainter.RenderHint.Antialiasing)
        q.translate(-area.x(), -area.y())
        self._paint_card(q, card, age)
        q.end()
        opacity, left = self._pose()
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        p.setOpacity(opacity)
        p.translate(card.center().x(), card.center().y() - 22.0 * left)
        p.rotate(-1.6 * left)
        p.scale(1.0 - 0.04 * left, 1.0 - 0.04 * left)
        p.translate(-card.center().x(), -card.center().y())
        p.drawPixmap(area.topLeft(), sheet)
        p.end()

    def _paint_card(self, p, card, age):
        W, M = self.W, self.M
        p.setPen(Qt.PenStyle.NoPen)
        for i in range(7):                                   # мягкая тень слоями (у летящего бланка отстаёт дальше)
            p.setBrush(QColor(0, 0, 0, 14))
            p.drawRoundedRect(card.translated(3 + i, 6 + i * 1.5).adjusted(-i * 0.6, -i * 0.6, i * 0.6, i * 0.6), 5, 5)
        paper = QLinearGradient(card.topLeft(), card.bottomLeft())
        paper.setColorAt(0.0, QColor(245, 235, 210))
        paper.setColorAt(1.0, QColor(231, 218, 186))
        p.setBrush(paper)
        p.drawRoundedRect(card, 3, 3)
        p.setPen(QPen(QColor(80, 110, 150, 30), 1.0))        # бледная линовка, как на карточке из картотеки
        y = card.top() + 86
        while y < card.bottom() - 14:
            p.drawLine(QPointF(card.left() + 8, y), QPointF(card.right() - 8, y))
            y += 28
        p.setPen(QPen(QColor(60, 40, 20, 40), 1.0))
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawRoundedRect(card, 3, 3)

        # заголовок маркером и красная чёрточка под ним
        p.setFont(_marker(15))
        p.setPen(INK)
        th = QFontMetrics(_marker(15)).height()
        p.drawText(QRectF(card.left() + M, card.top() + self._title_y, W - 2 * M, th), LEFT_MID, self.title)
        tw = QFontMetrics(_marker(15)).horizontalAdvance(self.title)
        p.setPen(QPen(QColor(RED.red(), RED.green(), RED.blue(), 170), 2.2, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        ly = card.top() + self._title_y + th + 3
        p.drawLine(QPointF(card.left() + M, ly), QPointF(card.left() + M + min(tw, W - 2 * M), ly + 1.0))

        if self.body:
            p.setFont(_hand(13))
            p.setPen(INK)
            p.drawText(QRectF(card.left() + M, card.top() + self._body_y, W - 2 * M, self._body_h), TEXT_FLAGS, self.body)

        if self.field is not None:
            if self.field.get("label"):
                p.setFont(_hand(11))
                p.setPen(LAB)
                p.drawText(QRectF(card.left() + M, card.top() + self._label_y, W - 2 * M, 20), LEFT_MID, self.field["label"])
            if self._edit_shot is not None:
                p.drawPixmap(QPointF(card.left() + M, card.top() + self._field_y), self._edit_shot)
            focused = self.edit.hasFocus()
            p.setPen(QPen(QColor(42, 33, 24, 230 if focused else 150), 2.4 if focused else 1.6, Qt.PenStyle.SolidLine,
                          Qt.PenCapStyle.RoundCap))
            fy = card.top() + self._field_y + 34
            p.drawLine(QPointF(card.left() + M, fy), QPointF(card.right() - M, fy))
            if self._note is not None:
                level, msg = self._note
                p.setFont(_hand(11))
                p.setPen(RED if level == "err" else AMBER if level == "warn" else QColor(42, 33, 24, 140))
                p.drawText(QRectF(card.left() + M, card.top() + self._note_y, W - 2 * M, 22), LEFT_MID, msg)

        self._paint_buttons(p, card)
        self._paint_pin(p, card, age)

    def _paint_buttons(self, p, card):
        fm = QFontMetrics(_marker(11))
        for i, (label, _key) in enumerate(self.buttons):
            r = self._rects[i]
            hov = self._hover == i
            down = hov and self._down
            lift = 0.0 if down else (2.5 if hov else 0.0)
            b = r.translated(0, -lift + (1.0 if down else 0.0))
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(0, 0, 0, 70 if hov else 52))
            p.drawRoundedRect(b.translated(2.0, 3.0 + lift), 3, 3)
            main = i == 0
            p.setBrush(QColor(176, 48, 38) if main else QColor(226, 210, 172))
            if main and hov:
                p.setBrush(QColor(192, 58, 46))
            p.drawRoundedRect(b, 3, 3)
            p.setPen(QPen(QColor(255, 255, 255, 60) if main else QColor(90, 70, 40, 90), 1.0))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawRoundedRect(b.adjusted(0.5, 0.5, -0.5, -0.5), 3, 3)
            p.setFont(_marker(11))
            p.setPen(QColor(250, 240, 215) if main else INK)
            p.drawText(b, CENTER, label)
            if self.edit is None and self._kfocus == i:      # клавиатурный фокус — пунктир вокруг кнопки
                pen = QPen(QColor(42, 33, 24, 160), 1.2, Qt.PenStyle.DashLine)
                p.setPen(pen)
                p.setBrush(Qt.BrushStyle.NoBrush)
                p.drawRoundedRect(b.adjusted(-4, -4, 4, 4), 4, 4)
        del fm

    @staticmethod
    def _paint_pin(p, card, age):
        """Красная булавка: занесена над бланком и втыкается."""
        x01 = _clamp((age - ENTER_TIME * 0.4) / (ENTER_TIME * 0.6))
        if x01 <= 0.0:
            return
        rise = (1.0 - x01) ** 3                              # мягко опускается вместе с посадкой бланка
        p.save()
        p.setOpacity(_clamp(x01 * 3.0))
        r = 8.0 * (1.0 + 0.6 * rise)
        x, y = card.center().x(), card.top() + 18.0
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(0, 0, 0, int(90 * max(0.4, 1.0 - 0.4 * rise))))
        p.drawEllipse(QPointF(x + 2.0 + 8.0 * rise, y + 3.0 + 11.0 * rise), r, r)
        gr = QRadialGradient(QPointF(x - 2.5, y - 2.5), r * 1.4)
        gr.setColorAt(0.0, QColor(255, 140, 120))
        gr.setColorAt(0.45, QColor(200, 48, 38))
        gr.setColorAt(1.0, QColor(110, 20, 16))
        p.setBrush(gr)
        p.drawEllipse(QPointF(x, y), r, r)
        p.restore()


# ---------------------------------------------------------------------- удобные функции
def ask_text(parent, title, label, text="", ok="Готово", cancel="Отмена", allow_empty=False, check=None,
             warn_ok=None, max_len=60):
    """Строка ввода на бумажном бланке. Возвращает текст или None, если отменили."""
    d = PaperDialog(parent, title, "", field={"label": label, "text": text, "max": max_len},
                    buttons=[(ok, "ok"), (cancel, "cancel")], cancel="cancel", check=check,
                    allow_empty=allow_empty, warn_ok=warn_ok)
    d.exec()
    return d.value if d.key == "ok" else None


def ask(parent, title, text, buttons, cancel=None):
    """Вопрос с кнопками [(подпись, ключ), ...] (первая — главная, стоит справа). Возвращает ключ нажатой."""
    d = PaperDialog(parent, title, text, buttons=buttons, cancel=cancel)
    d.exec()
    return d.key


def notice(parent, title, text, ok="Понятно"):
    ask(parent, title, text, [(ok, "ok")], cancel="ok")
