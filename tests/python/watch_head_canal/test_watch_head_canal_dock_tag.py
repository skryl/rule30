from unittest import TestCase

from research.general.rule30.rule30 import words
from research.watch_head_canal.dock.watch_head_canal_dock import OFFSETS, opening
from research.watch_head_canal.dock_tag.watch_head_canal_dock_tag import lock, ordinary, read, reports, trace


class DockTag(TestCase):
    def test_read(self):
        for i, x in enumerate((747, 951019, 5030635)):
            self.assertEqual(read(2*x), (4+6*i, 1))
            self.assertEqual(read(2*x+1), (4+6*i, 0))
        self.assertIsNone(read(0))

    def test_rejected(self):
        with self.assertRaises(ValueError):
            trace(1)
        self.assertGreater(lock(), 10)

    def test_replay(self):
        for w in ("00", "01", "10", "11"):
            self.assertEqual(ordinary(w), reports(w))

    def test_labels(self):
        for w in words(3):
            if len(w) < 2:
                continue
            expected = []
            for j, b in enumerate(w):
                expected.append((opening(len(w), 100)+OFFSETS[j], 4+6*j, int(b)))
                if b == "1":
                    break
            self.assertEqual(reports(w, 100), expected)
