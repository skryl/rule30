"""Raw controls, generated arithmetic, true release and diagnostic edits."""

from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE
from research.track.spool import spindle_portal as portal


class Encoder(TestCase):
    def test_bounds_and_exterior(self):
        for program in ("", "+-.?!10", portal.script(1)):
            a, b = (portal.install(program, bit) for bit in range(2))
            self.assertEqual((a.row.left, a.row.right), ("0", "0"))
            self.assertEqual(len(a.row.data), a.cut+32+4*a.budget)
            self.assertLessEqual(len(a.row.data), 1876*len(program)+150)
            self.assertLessEqual(a.delay+a.budget, 1290*len(program)+28)
            self.assertEqual(a.row.data[:-3], b.row.data[:-3])
            self.assertEqual((a.row.data[-3:], b.row.data[-3:]), ("000", "100"))

    def test_invalid_input(self):
        for arguments in (("z", 0, 0), ("", 3, 0), ("-", 0, -1)):
            with self.assertRaises(ValueError):
                portal.install(*arguments)
        with self.assertRaises(ValueError):
            portal.paired(0, 1, 0, 1)


@skipUnless(EXE.is_file(), "build orbit_fast")
class Physical(TestCase):
    def test_conversion_and_parity(self):
        for program, pin, n in [("", 0, 0), ("1", 0, 0), ("1", 1, 1),
                                ("+++.-", 1, 2), ("1?11", 1, 3), ("1!000", 0, 4)]:
            row = portal.install(program, pin)
            report = portal.replay(row)
            self.assertEqual((report.departure, report.trit), (15*n+23+n%2, 2*(n%2)))

    def test_repeated_control_and_release(self):
        row = portal.install(portal.script(1), 1)
        z = portal.replay(row)
        self.assertEqual((z.departure, z.trit), (503, 0))
        self.assertEqual([v.release for v in z.visits], [0]*15+[1])
        for i in range(1, 16, 2):
            p = z.visits[i]
            self.assertEqual(p.target, 0)
            self.assertEqual(p.middle[1:], str(p.low ^ p.high)+str(p.low ^ (1-p.release)))
            self.assertEqual(p.written, 1-(p.low & p.high) if p.release else p.low | p.high)
            if i < 15:
                q = z.visits[i+2]
                self.assertEqual((q.low, q.high), (1-p.low, p.high ^ (1-p.low)))
                t = portal.replay(row, flip=("low", i))
                self.assertEqual(t.departure, z.departure)
                self.assertEqual(t.visits[i+2].high, 1-q.high)

    def test_full_truth_table(self):
        for low, high, select in product(range(2), repeat=3):
            row = portal.paired(1, select, low, high)
            result = portal.replay(row)
            p = result.visits[15]
            self.assertEqual((p.time, p.origin), (57642, -24063))
            self.assertEqual((p.low, p.high, p.target, p.release), (low, high, 0, 1-select))
            self.assertEqual(p.written, (low | high) if select else 1-(low & high))
            q = portal.replay(row, flip=("release", 15)).visits[15]
            self.assertEqual(q.written != p.written, low == high)
            if low == high == 1:
                t = portal.replay(row, flip=("low", 13)).visits[15]
                self.assertEqual((t.low, t.high, t.written), (0, 0, 1-select))


if __name__ == "__main__":
    main()
