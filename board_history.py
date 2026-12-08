"""Отмена действий (Ctrl+Z): снимки доски в памяти, картинки — во временной папке."""
import json
import tempfile
from pathlib import Path

from PySide6.QtCore import QTimer, Qt
from PySide6.QtGui import QKeySequence, QShortcut
from PySide6.QtWidgets import QApplication

LIMIT = 60
VIEW_KEYS = ("cur", "pinned", "open", "rx", "y")      # листание и положение блокнота — не правка


class History:
    def __init__(self, view, read_board, photo_cls, dossier_cls):
        self.view, self.read = view, read_board
        self.photo_cls, self.dossier_cls = photo_cls, dossier_cls
        self.tmp = tempfile.TemporaryDirectory(prefix="board_undo_")
        self.dir = Path(self.tmp.name)
        (self.dir / "images").mkdir()
        self.reset()
        self.timer = QTimer(view)
        self.timer.timeout.connect(self.poll)
        self.timer.start(400)
        QShortcut(QKeySequence("Ctrl+Z"), view).activated.connect(self.undo)

    def reset(self):
        self.stack, self.base, self.seen = [], None, None

    def busy(self):
        v = self.view
        return (QApplication.mouseButtons() != Qt.MouseButton.NoButton or v.scene().editing is not None
                or any(getattr(o, "ed_g", None) is not None for o in v.overlays)   # вводят название группы
                or v._label_edit is not None or v.drawer.busy or bool(v._ghosts)
                or QApplication.activeModalWidget() is not None)

    def _image(self, card):
        folder = self.dir / "images"
        found = next(folder.glob(card.uid + ".*"), None)
        return "images/" + (found.name if found else card.store_image(folder))

    def snapshot(self):
        """(ключ для сравнения, данные) — то же, что уходит в board.json."""
        board, cards = self.view.scene(), []
        for card in sorted(board.cards, key=lambda c: c.zValue()):
            d = card.to_dict()
            if isinstance(card, self.photo_cls):
                d["image"] = self._image(card)
            elif isinstance(card, self.dossier_cls) and card.photo is not None:
                d["photo"]["image"] = self._image(card.photo)
            cards.append(d)
        data = {"version": 1, "cards": cards,
                "threads": [{"a": t.a.uid, "b": t.b.uid, "color": t.color_key, "label": t.label,
                             "len": round(t.length, 1) if t.length else None} for t in board.threads],
                "clips": [{"owner": c.owner.uid, "other": c.other.uid, "kind": c.kind,
                           "pos": [round(c.pos.x(), 2), round(c.pos.y(), 2)], "ang": round(c.ang, 2)}
                          for c in board.clips]}
        self.view.overlay_save(data)
        key = dict(data, cards=sorted(({k: v for k, v in d.items() if k != "z"} for d in cards),
                                      key=lambda d: str(d.get("id"))))
        if "notebook" in key:
            key["notebook"] = {k: v for k, v in key["notebook"].items() if k not in VIEW_KEYS}
        return json.dumps(key, sort_keys=True, ensure_ascii=False), json.dumps(data, ensure_ascii=False)

    def _commit(self, snap):
        if self.base is not None and snap[0] != self.base[0]:
            self.stack = (self.stack + [self.base])[-LIMIT:]
        self.base = snap

    def poll(self):
        if self.busy():
            return
        try:
            snap = self.snapshot()
        except Exception as ex:                       # отмена не должна ронять доску
            print(f"[undo] {ex}", flush=True)
            return
        if snap[0] == self.seen:                      # два одинаковых подряд: анимации улеглись
            self._commit(snap)
        self.seen = snap[0]

    def undo(self):
        if self.busy():
            return
        self._commit(self.snapshot())                 # учесть самое свежее действие
        if not self.stack:
            return
        old = self.stack.pop()
        data, now = json.loads(old[1]), json.loads(self.base[1])
        v = self.view
        center = v.mapToScene(v.viewport().rect().center())
        data["view"] = {"center": [center.x(), center.y()], "zoom": v.transform().m11()}
        if "notebook" in data and "notebook" in now:
            data["notebook"].update({k: now["notebook"][k] for k in VIEW_KEYS if k in now["notebook"]})
        (self.dir / "board.json").write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        v.quiet_load = True
        try:
            self.read(v.scene(), v, self.dir, intro=False, fly=False)
        finally:
            v.quiet_load = False
        v.scene().mark_dirty()
        self.base, self.seen = old, old[0]
