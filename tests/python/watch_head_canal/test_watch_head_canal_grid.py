from unittest import TestCase

from research.general.rule30.rule30 import words
from research.watch_head_canal.grid.watch_head_canal_grid import STRIDE, compact_row, delay, patch, replay, verify


class Grid(TestCase):
    def test_all_words(self):
        for w in words(7):
            p = verify(w)
            self.assertEqual(p.writes, 3*len(w))
            if "1" not in w:
                self.assertIsNone(p.first)
                self.assertIsNone(p.command)
            else:
                i = w.index("1")
                self.assertEqual(p.command, 9*len(w)+3*i+2)
                self.assertEqual(p.first, STRIDE*(delay(len(w))+i)+5)
                self.assertLess(p.window[0], p.first)
                self.assertLess(p.first, p.window[1])

    def test_late(self):
        p = verify("0"*99+"101")
        self.assertEqual(p.command, 9*102+3*99+2)
        self.assertLess(p.window[0], p.first)

    def test_literal(self):
        for w in words(4):
            self.assertEqual(list(patch(w).values()), list(map(int, w)))
            x = compact_row(w)
            base = compact_row("0"*len(w))
            differences = {x.start+i for i, (a, b) in enumerate(zip(x.data, base.data, strict=True))
                           if a != b}
            self.assertEqual(differences, {i for i, b in patch(w, compact=True).items() if b})

    def test_ordinary(self):
        for w in words(3):
            self.assertEqual(replay(w)[1], STRIDE*(w.index("1")+1)+5 if "1" in w else None)

    def test_input(self):
        with self.assertRaises(ValueError):
            verify("1102")
