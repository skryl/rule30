import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_sixteen_tag.hidden_tile_holly_sixteen_tag import BEAT, DEADLINES, PERIOD, WORDS, matches, replay, step
from research.general.orbits.orbits import EXE


class SixteenTagTests(unittest.TestCase):
    def test_tapes(self):
        self.assertEqual(len(set(WORDS)), 10)
        for w, deadline in zip(WORDS, DEADLINES, strict=True):
            first = None
            for k in range(12):
                self.assertIn(w, WORDS)
                if not w and first is None:
                    first = k
                w = step(w, k)
            self.assertEqual(first, deadline)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("000")
        with self.assertRaises(ValueError):
            replay("111", 0)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_reads(self):
        for w in WORDS:
            with self.subTest(w=w):
                _, path, _ = replay(w, 3, right="1010011")
                self.assertEqual(path[0], w)
                self.assertEqual(path[1:], tuple(step(u, k) for k, u in enumerate(path[:-1])))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_reread_and_alarm(self):
        _, path, healthy = replay("011", full=True)
        self.assertEqual(path, ("011", "11", "1", "011", "11", "1", "011"))
        self.assertEqual(healthy[:3*PERIOD], healthy[3*PERIOD:])
        self.assertEqual(matches(healthy), ())
        _, path, other = replay("1011", full=True, right="1110")
        self.assertEqual(path, ("1011", "011", "11", "1011", "011", "11", "1011"))
        self.assertEqual(other, healthy)
        _, path, alarm = replay("01011", full=True)
        self.assertEqual(path, ("01011", "1011", "011", "11", "1", "", ""))
        self.assertEqual(matches(alarm), (5*PERIOD+653,))
        changes = [k for k, (a, b) in enumerate(zip(alarm, healthy, strict=True)) if a != b]
        self.assertEqual(changes, [5*PERIOD+BEAT])


if __name__ == "__main__":
    unittest.main()
