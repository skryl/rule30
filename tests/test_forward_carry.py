"""Direct short-period and long-distance tests for the recurring selector."""
from itertools import product
import unittest

from research.forward.carry import forward_carry as m
from research.forward.reach.forward_reach import program, toggle
from research.general.orbits.orbits import EXE
from research.general.ring_scan.ring_scan import direct


class ForwardCarry(unittest.TestCase):
    def test_schedule(self):
        self.assertEqual(len(m.PLANS), 32)
        for extra in range(32):
            g = m.far(extra)
            self.assertEqual(g.site, 12840+extra)
            self.assertLessEqual(g.use-g.load, 1675)
            self.assertEqual(m.far(extra+32).write, g.write+16)
            self.assertEqual(m.far(extra+32).use, g.use+16)

    def test_all_local_actions(self):
        for extra in range(32):
            g = m.far(extra)
            # The long flight ends with the high part of a settled wave.
            # Take the matching phase of a single-one run.
            start = []
            for q in (1, 0):
                t = 6400 + (g.load % 16) + 4*(1-q)
                x = direct(1, 2*t+1, t) >> (2*t+1-4260)
                start.append(x)
            a = 4261 + (1-extra % 2)
            for v in range(16):
                w = []
                for x in start:
                    w.append(direct(x | (v << a), a+4, g.write-g.load))
                self.assertEqual((w[0] >> a & 3) ^ (v & 3), 1)
                self.assertEqual((w[1] >> a & 3) ^ (v & 3), 2)
                r = direct(w[0], a+4, g.use-g.write)
                s = (w[0] >> a & 1) ^ g.swap
                self.assertEqual((r ^ w[0]) >> a, 4 if s else 8)

    def test_long_flight(self):
        for y, extra in product(range(2), (0, 11, 31, 96)):
            g = m.far(extra)
            x = program(y, 1) | ((extra % 16) << g.site)
            z = m.operation(x, g)
            self.assertEqual(z.report, x >> g.site & 1)
            self.assertEqual(z.load[1], z.use[1])
            self.assertEqual(z.write[:2], z.use[:2])

    def test_actual_visits(self):
        g, high, mask, rows = m.visits(1, 18, 5)
        self.assertEqual(g, m.Gate(39, 0, 222, 626, 1))
        self.assertEqual((high, mask), (41, 1))
        self.assertEqual([w.high for w in rows], [0, 0, 1, 1, 0])
        self.assertEqual(rows[0], rows[4])
        for u, v in zip(rows, rows[1:]):
            self.assertEqual(u.write[0], v.load[0])
            self.assertEqual(u.report ^ v.report, 1)
            self.assertEqual(u.use[3], v.write[3])

    def test_substitution(self):
        g = m.search(0, 39)
        for v in range(16):
            z = m.operation(program(0, 1) | (v << g.site), g)
            self.assertEqual(z.write[:2], toggle(z.load[:2], 1))
            self.assertEqual(z.use[2:], toggle(z.write[2:], z.write[0]))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for physical replay")
    def test_native(self):
        for g in (m.far(23), m.search(1, 39)):
            x = program(1, 1) | (11 << g.site)
            m.check_native(x, g, m.operation(x, g))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            m.far(-1)
        with self.assertRaises(ValueError):
            m.address(1, 17)
        with self.assertRaises(ValueError):
            m.search(1, 38)
        with self.assertRaises(ValueError):
            m.search(1, 39, 1)
        with self.assertRaises(ValueError):
            m.visits(1, 18, 0)


if __name__ == "__main__":
    unittest.main()
