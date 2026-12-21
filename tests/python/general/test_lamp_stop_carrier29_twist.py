from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_twist as lib
from research.general.lamp_stop.carrier29_pair import Signal
from research.general.orbits.orbits import EXE


class TwistTest(TestCase):
    def test_order(self):
        for c in lib.HALF:
            self.assertEqual((len(lib.pair.field(c, 0)), c.count("0")), (1244, 11))
        with self.assertRaises(ValueError):
            lib.board("", [(1, lib.Banks("101", "10"))])
        with self.assertRaises(ValueError):
            lib.board("", [(2, lib.Banks("", ""))])
        seq = [(0, lib.Banks("11", "10")), (1, lib.Banks("11", "10"))]
        x = lib.board("10", seq)
        y = lib.board("10", [(0, lib.Banks("11", "11")), seq[1]])
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        changes = [-i for i in range(x.start, 20) if x[i] != y[i]]
        first = lib.counter.port(2)+328+3*1244
        self.assertTrue(changes)
        self.assertTrue(all(first <= i < first+1244 for i in changes))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_independent_controls(self):
        for b, x, y in product((0, 1), "01", "01"):
            group = [(b, lib.Banks(x, y))]
            delta = (2*b-1)*(int(x)-int(y))
            _, readings, total = lib.observe("", group)
            self.assertEqual(total, delta)
            self.assertEqual(readings, [Signal(0, b), Signal(int(b == int(x)), 1-b),
                                        Signal(delta, b)])
        groups = [(1, lib.Banks("111", "000")), (0, lib.Banks("00", "10")),
                  (0, lib.Banks("1", "0"))]
        self.assertEqual(lib.observe("101", groups)[2], 5)


if __name__ == "__main__":
    main()
