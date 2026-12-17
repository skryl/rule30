"""Sharp three-cycle bound, stock phase and literal permit interventions."""

from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay.permit.tag_relay_permit import source
from research.tag_relay.stock.tag_relay_stock import ANCHOR, MARK, PERIOD, TAPES, WEST, board, count, left, replay


class Bound(unittest.TestCase):
    def test_sharp(self):
        for n in range(1, 51):
            p = ("1",)*(n-1)+("",)
            self.assertEqual(source(count(p, 0), "111", p).index(""), 3*n)

    def test_small_programs(self):
        for n in range(1, 4):
            for p in product(TAPES, repeat=n):
                for w in TAPES:
                    try:
                        words = source(8*n, w, p)
                    except ValueError:
                        continue
                    if "" in words:
                        self.assertLessEqual(words.index(""), count(p, 0))

    def test_errors(self):
        for p, r in (((), 0), (("",), -1)):
            with self.assertRaises(ValueError):
                count(p, r)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "requires orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_complete(self):
        x, z = (board(("",), w) for w in ("111", ""))
        self.assertEqual((x.start, x.left, x.right), (left(3), WEST, "0"))
        self.assertEqual(x.data[:-11], z.data[:-11])
        self.assertLessEqual(len(x.data), 10817+3*709278)
        out = replay(("",), "111", full=True)
        self.assertEqual(out.marks, (3*PERIOD+ANCHOR,))
        self.assertEqual(out.alarms, out.marks)

    def test_causal(self):
        # A 1 reproduces forever until the ordinary permit is suppressed.
        base = replay(("1",), "1")
        alt = replay(("1",), "1", flip=1)
        self.assertEqual(base.marks, ())
        self.assertEqual(base.alarms, ())
        self.assertEqual(alt.marks, (2*PERIOD+ANCHOR, 3*PERIOD+ANCHOR))
        self.assertEqual(alt.alarms, alt.marks[-1:])
        self.assertEqual([t for t, (a, b) in enumerate(zip(base.sensor, alt.sensor)) if a != b],
                         [2*PERIOD+MARK, 3*PERIOD+MARK])


if __name__ == "__main__":
    unittest.main()
