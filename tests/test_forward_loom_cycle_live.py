import unittest
from itertools import product

from research.forward_loom.cycle.forward_loom_cycle import HOLD, replay as finite
from research.forward_loom.cycle_live.forward_loom_cycle_live import Report, replay, script, supply


class CycleLiveTests(unittest.TestCase):
    def test_background(self):
        a = supply(20+8370*2)
        self.assertEqual(a[20:20+8370], a[20+8370:])
        self.assertNotEqual(a[20:20+930], a[20+930:20+1860])
        word = "".join(c+"1" for c in HOLD)
        self.assertEqual(int(word[::-1], 2), 179195)

    def test_uniform_alignment(self):
        self.assertEqual(script("0")[-36:], script("")[-36:])
        self.assertEqual(script("1")[-36:], script("00")[-36:])
        for n in range(4):
            for w in product("01", repeat=n):
                word = "".join(w)
                a, b = finite(word), replay(word, 3, (1 << 500)-1)
                self.assertEqual((a.writes, a.mark, a.first_gap),
                                 (b.ordinary, b.command, b.gap))

    def test_corruption(self):
        self.assertEqual(replay("0111"), Report(None, None, 4, 5, 362))
        self.assertEqual(replay("011011"), Report(41, 238, 2, 0, None))
        for k in (1, 3, 49):
            self.assertEqual(replay("0", k).edited_gap, 108+18*(k-1)+20)


if __name__ == "__main__":
    unittest.main()
