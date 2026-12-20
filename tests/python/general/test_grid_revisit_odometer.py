"""Unbounded pulse arithmetic and the physical selector at release."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.grid_revisit import grid_revisit_odometer as meter
from research.general.orbits.orbits import EXE


class Arithmetic(unittest.TestCase):
    def test_selector(self):
        for v in range(16):
            self.assertEqual(meter.gate(v, True) != meter.gate(v, False), v % 4 in (1, 2))

    def test_bad_count(self):
        with self.assertRaises(ValueError):
            meter.install([], "", count=-1)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Release(unittest.TestCase):
    def test_every_low_input(self):
        for a in range(8):
            _, visits = meter.replay([], "", count=a)
            self.assertEqual(len(visits), 1)
            self.assertEqual(visits[0].pair, "00")
            self.assertEqual(visits[0].output, meter.gate(a, True))

    def test_length_and_both_pins(self):
        rows = [meter.install([], "0100", i, 1) for i in range(4)]
        self.assertEqual({(r.left, r.right) for r in rows}, {("0", "0")})
        self.assertEqual(len({r.data[:-9] for r in rows}), 1)
        for s, row in enumerate(rows):
            self.assertEqual((row[6], row[7]), (s//2, s%2))
            _, seen = meter.replay([], "0100", s, 1)
            self.assertEqual(seen[-1].count, 2 + s)
        self.assertEqual(meter.install([], "1111", 0, 1).start, rows[0].start)

    def test_high_taps(self):
        _, sequence = meter.replay([], "1"*32, 3, 14)
        self.assertEqual([b.count for b in sequence], list(range(14, 50)))
        self.assertEqual([b.pair for b in sequence], ["11"]*35 + ["00"])

    def test_regenerated_state_and_one_site_change(self):
        jobs = (meter.Job("1"),)
        _, before = meter.replay(jobs, "1100011", count=8)
        _, after = meter.replay(jobs, "1100011", count=8, override=True)
        self.assertEqual(before[:-1], after[:-1])
        self.assertEqual(before[-1], meter.Beat(13, 89917, -1676, "00", 1))
        self.assertEqual(after[-1], meter.Beat(13, 89917, -1676, "00", 0))


if __name__ == "__main__":
    unittest.main()
