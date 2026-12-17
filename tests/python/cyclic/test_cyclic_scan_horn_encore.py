import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.cyclic.scan_horn_encore.cyclic_scan_horn_encore import ANCHOR, PERIOD, TICKS, contact, dates, model, replay
from research.general.orbits.orbits import EXE


class HornEncore(unittest.TestCase):
    def test_all_source_cuts(self):
        for p, q, r in product(range(3), range(3), range(5)):
            late = dates(p, q)[1]
            j = contact(p, q, r)
            for a, u, v, w in product("01", repeat=4):
                words = model(p, q, r, a+u+v+w, 5)
                self.assertEqual(words[3+p+q], u+"000")
                old = ("0100", "1000") if v == "1" else ("", "")
                new = ("1000", "0100") if w == "1" else ("", "")
                self.assertEqual(words[late:j+1], (old*(r+1))[:-1])
                self.assertEqual(words[j+1:], (new*3)[:-1])

    def test_invalid(self):
        for word in ("11", "011", "abc", "00001"):
            with self.assertRaises(ValueError):
                model(0, 1, 3, word, 1)
        for p, q, r, n in ((-1, 2, 3, 1), (0, -1, 0, 1), (0, 1, -1, 2), (1, 1, 0, 0)):
            with self.assertRaises(ValueError):
                model(p, q, r, "0", n)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_three_changes_on_one_port(self):
        j = contact(0, 0, 0)
        modified = replay(0, 0, 0, "1010", cycles=2, right="01011")
        t = j*TICKS+2*PERIOD
        self.assertEqual(modified.flips, ((9*PERIOD, 7), (13*PERIOD, 7), (t, 7)))
        self.assertEqual(modified.alarms, tuple(m*TICKS+ANCHOR for m in (j+1, j+2)))
        self.assertEqual(modified.heads[j:], ("0100", "", ""))
        self.assertEqual(modified.contacts[-1], (t, "1", "0"))


if __name__ == "__main__":
    unittest.main()
