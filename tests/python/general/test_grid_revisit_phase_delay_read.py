"""Disjoint requests, signed updates and two live lookup variants."""

import unittest

from research.general.grid_revisit import grid_revisit_phase_delay_charge as charge
from research.general.grid_revisit import grid_revisit_phase_delay_read as read
from research.general.orbits.orbits import EXE, sample


class Installer(unittest.TestCase):
    def test_two_tick_probe(self):
        x = read.install("00", "11", "10", "HN")
        y = read.install("01", "11", "10", "HN")
        base = read.prepare(x)
        self.assertEqual(read.select(base, 1), read.prepare(y))
        self.assertEqual((base[read.pin(1)], read.prepare(y)[read.pin(1)]), (0, 1))
        # Include all sites where one of the new periods meets the finite part.
        for i in (base.start-7, base.start+len(base.data)-7):
            _, (bits,) = sample(x, [(2, i, 14)], "python")
            self.assertEqual(bits, "".join(str(base[i+j]) for j in range(14)))

    def test_independent_masks(self):
        rows = [read.install(a, b, "1", "N") for a in "01" for b in "01"]
        a, b, c, d = (int(x.data, 2) for x in rows)
        self.assertEqual((a ^ b).bit_count(), 14)
        self.assertEqual((a ^ c).bit_count(), 2)
        self.assertEqual((a ^ c) & (a ^ b), 0)
        self.assertTrue(a ^ b ^ c ^ d == 0)

    def test_charge(self):
        ops, enables = charge.encode("N0", "10")
        self.assertEqual(len(charge.rail()), 49113)
        self.assertEqual(len(ops), 170)
        self.assertEqual(ops[72], "N")
        self.assertEqual(ops[145], "0")
        self.assertEqual(enables.count("1"), 73+18)
        self.assertEqual(charge.cell(1, 0, 0), (1909, 1105420))
        self.assertEqual(charge.cell(1, 1, 1), (675407, 877076))

    def test_errors(self):
        with self.assertRaises(ValueError):
            read.install("1", "1", "0", "N0")
        with self.assertRaises(ValueError):
            read.install("1", "1", "1", "A")
        with self.assertRaises(ValueError):
            charge.encode("N", "")
        with self.assertRaises(ValueError):
            charge.encode("X", "0")


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Orbit(unittest.TestCase):
    def test_probe(self):
        h = read.replay("00", "11", "10", "HN", request=1)
        self.assertEqual((h.first_tick, h.readings), (149988, ("01",)))
        e = read.replay("00", "11", "10", "HN", request=1, flip=True)
        self.assertEqual((e.first_tick, e.readings), (149988, ("00",)))
        q = read.replay("00", "10", "10", "HN", request=1)
        self.assertIsNone(q.first_tick)

    def test_timed_request(self):
        h = read.replay("0", "1", "10", "HN", request=0, wait=1)
        self.assertEqual((h.first_tick, h.readings), (149988, ("01",)))
        z = read.replay("0", "0", "10", "HN", request=0, wait=1)
        self.assertIsNone(z.first_tick)
        with self.assertRaises(ValueError):
            read.replay("1", "0", "10", "HN", request=0, wait=1)

    def test_earliest(self):
        r = read.replay("11", "11", "10", "HN", count=2)
        self.assertEqual((r.first_tick, r.readings), (50328, ("11", "01")))

    def test_empty_charge(self):
        h = charge.replay(1, 0, 1, "", "", {17: "0N"}, continuous=True)
        self.assertEqual((h.tick, h.literal, h.output), (169922, 0, 1))
        self.assertEqual(h.register, ((1909, 55330, 0),))


if __name__ == "__main__":
    unittest.main()
