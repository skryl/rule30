import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_sixteen_quad.hidden_tile_holly_sixteen_quad import PERIOD, TAPES, matches, replay
from research.general.orbits.orbits import EXE


class QuadTests(unittest.TestCase):
    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("0")
        with self.assertRaises(ValueError):
            replay("1", "")

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_active(self):
        for w in TAPES:
            for op in "-=+":
                with self.subTest(w=w, op=op):
                    _, path, _, _ = replay(w, op, 5, right="101101")
                    self.assertEqual(path[0], w)
                    if not w or w == "01111":
                        self.assertEqual(path[-1], "")
                    elif w == "1111" and op == "+":
                        self.assertEqual(path[-1], "01111")
                    else:
                        self.assertEqual(path[-1], "1"*(len(w)+"-=+".index(op)-1))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_delayed_clock(self):
        _, _, low, healthy = replay("111", "=+-", 16, full=True)
        _, _, high, alarm = replay("1111", "=+-", 16, full=True)
        self.assertEqual(low, (2, 2, 3, 2))
        self.assertEqual(high, (3, 3, None, None))
        self.assertEqual(healthy[:PERIOD], healthy[15*PERIOD:])
        changes = [t for t, (a, b) in enumerate(zip(alarm, healthy, strict=True)) if a != b]
        self.assertEqual(changes, [66315+133973])
        self.assertEqual(matches(alarm), (15*PERIOD+653,))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_alarm(self):
        _, path, bits, trace = replay("1111", "+-", 11, full=True)
        self.assertEqual(bits, (3, None, None))
        self.assertEqual(path[5], "01111")
        self.assertEqual(matches(trace), (10*PERIOD+653,))
        _, _, bits, trace = replay("111", "+-", 11, full=True)
        self.assertEqual(bits, (2, 3, 2))
        self.assertEqual(matches(trace), ())


if __name__ == "__main__":
    unittest.main()
