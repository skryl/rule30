"""Finite cone and whole-receiver checks for the Ferry construction."""
import unittest

from research.watch_head_canal.ferry.watch_head_canal_ferry import check_cell, replay
from research.watch_head_canal.dual.watch_head_canal_dual import walk


class FerryTests(unittest.TestCase):
    def test_local_cell(self):
        check_cell()

    def test_three_dates(self):
        for u in range(3):
            for b in (0, 1):
                word = 0xCA31E2
                word ^= (walk(word, 4*u) & 1) ^ b
                r = replay(2, u, word)
                self.assertEqual((r.ray, r.sample), (2873, 4*u))
                self.assertEqual(r.stages, (b,)*(3-u))
                self.assertEqual(r.first_loss, 5748 if b else None)
                self.assertEqual(r.first_alarm, 5749 if b else None)
                self.assertEqual(replay(2, u, word, fresh=True), r)

    def test_every_stage_decisive(self):
        for i in range(4):
            for b in (0, 1):
                r = replay(3, 0, 0xA98E | b, flip=i, fresh=True)
                self.assertEqual(r.stages, (b,)*i + (1-b,)*(4-i))
                self.assertEqual(r.first_loss is None, bool(b))
                self.assertEqual(r.first_alarm is None, bool(b))

    def test_degenerate(self):
        self.assertEqual(replay(0, 0, 1).first_loss, 1150)
        with self.assertRaises(ValueError):
            replay(0, 1, 0)


if __name__ == "__main__":
    unittest.main()
