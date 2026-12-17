from unittest import TestCase

from research.general.rule30.rule30 import words
from research.watch_head_canal.dock.watch_head_canal_dock import DETECTOR, OFFSETS, opening, patch, replay, verify


class Dock(TestCase):
    def test_contact(self):
        for w in words(3):
            if not w:
                continue
            visits = verify(w)
            self.assertEqual(len(visits), w.index("1")+1 if "1" in w else len(w))
            for i, v in enumerate(visits):
                self.assertEqual(v.tick, opening(len(w), 0)+OFFSETS[i])
                self.assertEqual(v.address, 6*i+4)
                self.assertEqual(v.cell, 1-int(w[i]))
                self.assertEqual(v.word == DETECTOR, w[i] == "1")

    def test_late(self):
        visits = verify("001", 100)
        self.assertEqual(visits[-1].tick, opening(3, 100)+28080)
        self.assertEqual(visits[-1].address, 16)
        self.assertEqual(patch("001").data, patch("001", 100).data)

    def test_singletons(self):
        x = int(patch("000").data[::-1], 2)
        for i, w in enumerate(("100", "010", "001")):
            y = int(patch(w).data[::-1], 2)
            self.assertEqual(x ^ y, 1 << (28080-OFFSETS[i]))

    def test_ordinary(self):
        for w, expected in (("00", None), ("01", 33202), ("10", 32770), ("11", 32770)):
            self.assertEqual(replay(w)[1], expected)
        for t in (100, 32771, 33201):
            self.assertEqual(replay("00", (t, t-33202))[1], 33202)
            self.assertIsNone(replay("01", (t, t-33202))[1])

    def test_bounds(self):
        for w in ("", "1100", "2"):
            with self.assertRaises(ValueError):
                patch(w)
