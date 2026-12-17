import unittest

from research.compass_growth.counter_race_gate.compass_growth_counter_race_gate import Frame, Result, advance, bit, replay, setup, switch
from research.compass_growth.counter_race_grid.compass_growth_counter_race_grid import BACK, D0, D1, Watch


class TestGate(unittest.TestCase):
    def test_contact(self):
        self.assertEqual(replay(), Result(56635, 22315, 3443, 20, 4, ((56635, 4),),
                                          61212, 63518, 6884, 62356))

    def test_one_site(self):
        for x in (0, 11, 4000):
            index = 9+x+29
            raw = Frame(10, 9, 5 << (index-1), Watch(D0, x))
            changed = switch(raw)
            self.assertEqual((raw.w, raw.zero, raw.t), (changed.w, changed.zero, changed.t))
            self.assertEqual(raw.row ^ changed.row, 1 << index)
            self.assertEqual((bit(raw), bit(changed)), (0, 1))
            a, b = advance(raw), advance(changed)
            self.assertEqual((a.w.pc, b.w.pc), (D1, BACK))
            self.assertEqual((a.row >> index & 1, b.row >> index & 1), (1, 0))

    def test_independent_depths(self):
        for k in range(9):
            for d in range(9):
                b, c, r = setup(k, d)
                m = (b.x+b.y//3)//3**k
                self.assertEqual(m % 3, 2)
                self.assertLess(r, m)
                self.assertLessEqual(b.u+r, b.h+m)
                self.assertEqual(b.u-b.h, 6*3**k)
                self.assertEqual(c.u, c.h)
                for _ in range(d+1):
                    self.assertEqual(r % 3, 0)
                    r //= 3
                self.assertEqual(r % 3, 1)

    def test_invalid(self):
        for k, d in ((-1, 0), (0, -1)):
            with self.assertRaises(ValueError):
                setup(k, d)


if __name__ == "__main__":
    unittest.main()
