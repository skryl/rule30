from research import REPO_ROOT
from itertools import product
from pathlib import Path
import unittest

from research.watch_head_canal.solo_limit_four import watch_head_canal_solo_limit_four as four


class FourTests(unittest.TestCase):
    def test_checked_relation(self):
        file = REPO_ROOT.joinpath("Rule30") / "WatchHeadCanalSoloLimitFourTable.lean"
        self.assertIn(four.lean_table(), file.read_text())

    def test_minimum_distance(self):
        for d in (0, 1):
            x = four.patch(0, 0, 0, d)
            y = four.patch(0, 1, 0, d)
            self.assertEqual(x ^ y, (1 << 35) | (1 << 37))
            self.assertEqual(four.rank((x >> 35) & 31), 2)

    @unittest.skipUnless(four.EXE.is_file(), "make orbit_fast")
    def test_all_controls(self):
        for a, b, c, d in product(range(2), repeat=4):
            expected = 554 if a else 578 if b else 604 if c else None if d else 633
            for suffix in ("", "110101101"*31):
                scalar = four.replay(a, b, c, d, suffix=suffix, backend="scalar")
                fast = four.replay(a, b, c, d, suffix=suffix)
                self.assertEqual(scalar[1:], fast[1:])
                self.assertEqual(fast[3], expected)

    @unittest.skipUnless(four.EXE.is_file(), "make orbit_fast")
    def test_last_intervention(self):
        for j in range(137, 156):
            for d in (0, 1):
                base = four.replay(0, 0, 0, d, site=j)
                edit = four.replay(0, 0, 0, d, site=j, flip=True)
                self.assertEqual(base[2], [2, 1, 0])
                self.assertEqual(base[2], edit[2])
                self.assertEqual(base[3] is None, bool(d))
                self.assertNotEqual(base[3] is None, edit[3] is None)


if __name__ == "__main__":
    unittest.main()
