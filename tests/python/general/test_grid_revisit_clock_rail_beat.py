"""Trace the stationary meter from tick zero on a single native run."""

import unittest

from research.general.grid_revisit import grid_revisit_clock_rail_beat as b


class StationaryMeter(unittest.TestCase):
    def test_one_bit_and_common_exterior(self):
        west = "".join(str((0xC3E527ABB3C80F5 >> ((24+t) % 60)) & 1) for t in range(120))
        for n in range(9):
            program = "+".ljust(n, ".") if n else ""
            m, x = b.install(program, 0)
            _, y = b.install(program, 1)
            self.assertEqual(m.size, 4*((n+3)//4))
            self.assertEqual((x.left, x.start, x.right), (y.left, y.start, "0"))
            self.assertEqual("".join(str(x[-i]) for i in range(120)), west)
            self.assertEqual(int(x.data, 2) ^ int(y.data, 2), 4)
            self.assertEqual((x[m.offset-2], y[m.offset-2]), (0, 1))

    def test_bad_report(self):
        m = b.layout(4)
        for tick, bit in [(m.base-60, 0), (m.base+1, 1), (m.base+300, 0), (m.base, 2)]:
            with self.assertRaises(ValueError):
                m.decode(tick, bit)
        with self.assertRaises(ValueError):
            b.install("x", 0)

    @unittest.skipUnless(b.EXE.is_file(), "needs orbit_fast")
    def test_raw_clock(self):
        for p, a, tick, bit, q in [
            ("", 0, 5804, 1, 0), ("", 1, 5804, 0, 1),
            ("O", 1, 16229, 1, 3), ("EE", 0, 26654, 1, 4),
            ("+.-", 1, 36719, 0, 1), ("~E~O", 0, 47084, 1, 0),
            ("~E~O", 1, 47204, 0, 5)
        ]:
            r = b.read(p, a, pad=False)
            self.assertEqual((r.tick, r.bit, r.decoded), (tick, bit, q))

    @unittest.skipUnless(b.EXE.is_file(), "needs orbit_fast")
    def test_padded_and_second_bit(self):
        for p, a, q in [("+-.~EOeo", 1, 0), ("+", 0, 1), ("E", 0, 2), ("O", 1, 3)]:
            self.assertEqual(b.read(p, a).decoded, q)
            self.assertEqual(b.read(p+"O", a).bit, 1-(q//2 % 2))


if __name__ == "__main__":
    unittest.main()
