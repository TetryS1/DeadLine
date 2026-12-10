"""Шпаргалка по управлению (F1): лист бумаги поверх доски. F1, Esc или клик — закрыть."""
from PySide6.QtCore import QElapsedTimer, QPointF, QRectF, Qt, QTimer
from PySide6.QtGui import QColor, QLinearGradient, QPainter, QPen, QPixmap, QTextDocument
from PySide6.QtWidgets import QDialog

import paper_dialog

SECTIONS = (
    ("Доска", ("Колесо — зум, правая кнопка — двигать", "Двойной клик по пустому месту — записка",
               "Картинку — перетащить в окно или Ctrl+V", "Текст из буфера — Ctrl+V, выпадет записка", "Зажатое колёсико — меню (записка, газета, цвета, поиск, корзина)")),
    ("Карточки и нитки", ("Тянуть от булавки до другой карточки — нитка (повторить — убрать)",
                          "Двойной клик по нитке — подпись", "Подержать карточку не двигая — цепочка связей",
                          "Скрепка — у края нахлёста двух карточек", "Delete — удалить карточку под курсором")),
    ("Группы и блокнот", ("Обвести карточки мышью — меню групп", "Клик по ярлычку — переименовать, цвет, расформировать",
                          "Блокнот: тянуть лист за дырочки — вырвать, обратно на блокнот — вернуть",
                          "PageUp / PageDown — листать")),
    ("Дела", ("Ctrl+S — сохранить, Ctrl+Shift+S — сохранить как", "Ctrl+N — новая доска, Ctrl+O — открыть",
              "Ctrl+Z — отменить", "Колёсико по папке в ящике — переименовать или удалить",
              "Доска без названия сама пишется в «Черновик»")),
)
W, PAD, ENTER = 520, 24, paper_dialog.ENTER_TIME


class HelpSheet(QDialog):
    def __init__(self, parent, hand_font, marker_font):
        super().__init__(parent.window(), Qt.WindowType.FramelessWindowHint | Qt.WindowType.Dialog)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        win = parent.window()
        self.setGeometry(win.geometry())
        self.sheet = self._render(hand_font, marker_font, win.devicePixelRatioF())
        self.clock = QElapsedTimer()
        self.timer = QTimer(self)
        self.timer.setTimerType(Qt.TimerType.PreciseTimer)
        self.timer.timeout.connect(self._tick)

    def _render(self, hand_font, marker_font, ratio):
        ink, lab, red = paper_dialog.INK, paper_dialog.LAB, paper_dialog.RED
        family = ", ".join(f"'{n}'" for n in marker_font(13).families())
        doc = QTextDocument()
        doc.setDefaultFont(hand_font(12))
        doc.setDefaultStyleSheet(f"body{{color:{ink.name()}}} p{{margin:1px}} "
                                 f"h3{{color:{lab.name()};font-family:{family};font-size:13pt;margin-bottom:2px}}")
        body = "".join(f"<h3>{title}</h3>" + "".join(f"<p>• {line}</p>" for line in lines) for title, lines in SECTIONS)
        doc.setHtml(f"<body>{body}</body>")
        doc.setTextWidth(W - 56)
        h = int(doc.size().height()) + 92
        pm = QPixmap(int((W + 2 * PAD) * ratio), int((h + 2 * PAD) * ratio))
        pm.setDevicePixelRatio(ratio)
        pm.fill(Qt.GlobalColor.transparent)
        p = QPainter(pm)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        card = QRectF(PAD, PAD, W, h)
        p.setPen(Qt.PenStyle.NoPen)
        for i in range(7):                                   # та же тень и бумага, что у бланков сохранения
            p.setBrush(QColor(0, 0, 0, 14))
            p.drawRoundedRect(card.translated(3 + i, 6 + i * 1.5).adjusted(-i * 0.6, -i * 0.6, i * 0.6, i * 0.6), 5, 5)
        paper = QLinearGradient(card.topLeft(), card.bottomLeft())
        paper.setColorAt(0.0, QColor(245, 235, 210))
        paper.setColorAt(1.0, QColor(231, 218, 186))
        p.setBrush(paper)
        p.drawRoundedRect(card, 3, 3)
        p.setPen(QPen(QColor(60, 40, 20, 40), 1.0))
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawRoundedRect(card, 3, 3)
        p.setFont(marker_font(15))
        p.setPen(ink)
        title = QRectF(card.left() + 28, card.top() + 32, W - 56, 30)
        p.drawText(title, Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, "Помощь")
        tw = p.fontMetrics().horizontalAdvance("Помощь")
        p.setPen(QPen(QColor(red.red(), red.green(), red.blue(), 170), 2.2, Qt.PenStyle.SolidLine,
                      Qt.PenCapStyle.RoundCap))
        p.drawLine(QPointF(title.left(), title.bottom() + 2), QPointF(title.left() + tw, title.bottom() + 3))
        paper_dialog.PaperDialog._paint_pin(p, card, paper_dialog.ENTER_TIME)   # та же булавка, уже воткнутая
        p.translate(card.left() + 28, card.top() + 70)
        doc.drawContents(p)
        p.end()
        return pm

    def _tick(self):
        if self.clock.elapsed() >= ENTER * 1000:
            self.timer.stop()
        self.update()

    def showEvent(self, e):
        super().showEvent(e)
        self.clock.start()
        self.timer.start(8)

    def paintEvent(self, _):
        left = (1.0 - min(1.0, self.clock.elapsed() / (ENTER * 1000))) ** 4
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        p.fillRect(self.rect(), QColor(0, 0, 0, int(150 * (1.0 - left))))
        size = self.sheet.deviceIndependentSize()
        k = min(1.0, (self.height() - 30) / size.height(), (self.width() - 30) / size.width())
        p.setOpacity(1.0 - left)
        p.translate(self.width() / 2, self.height() / 2 - 22 * left)
        p.rotate(-1.6 * left)
        p.scale(k * (1.0 - 0.04 * left), k * (1.0 - 0.04 * left))
        p.drawPixmap(QRectF(-size.width() / 2, -size.height() / 2, size.width(), size.height()),
                     self.sheet, QRectF(self.sheet.rect()))

    def keyPressEvent(self, e):
        if e.key() in (Qt.Key.Key_F1, Qt.Key.Key_Escape):
            self.accept()

    def mousePressEvent(self, _):
        self.accept()
