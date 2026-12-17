"""Uniform absolute background and final read for finite Apex programs."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.beat.tag_relay_apex_beat import EVENT, SITE
from research.tag_relay_apex.overview.tag_relay_apex_return import board, issue, period, turn
from research.tag_relay_apex.selvedge.tag_relay_apex_selvedge import (Command, WEST, clocks, end_time, install,
                                     offset, panel, quiet, replay)


class Geometry(unittest.TestCase):
    def test_all_residues(self):
        self.assertEqual({clocks(t) for t in range(101)}, set(range(101)))
        for t in range(202):
            u = t+offset(clocks(t))
            self.assertEqual((u % 101, (u+662) % 101), (25, 81))
            self.assertEqual((3966+25*u) % 101, 46)
            self.assertLessEqual(3966+25*u, 25*t+636516)
            for r in range(101):
                self.assertEqual(quiet(662+r), stock(111+SITE+10*(u+662+r)))

    def test_bounds(self):
        self.assertRaises(ValueError, clocks, -1)
        self.assertRaises(ValueError, panel, (-1,))
        self.assertRaises(ValueError, replay, (), 0, following=0)
        self.assertRaises(ValueError, Command, 0, lambda y, b: y, lambda i: i)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(),
                     "build orbit_fast and preload_fast to check complete programs")
class Physical(unittest.TestCase):
    def test_inverse(self):
        for c in (0, 1, 3, 17):
            self.assertEqual(install(c, "10101100"), issue(c, "10101100"))

    def test_common_stock(self):
        for ks in ((), (0,)):
            p = panel(ks)
            self.assertEqual(p.end_time, end_time(ks))
            self.assertEqual(p.end_time, p.landing+662)
            self.assertEqual(len(p.data) % 101, 46)
            self.assertLessEqual(len(p.data), 3966+25*p.landing)
            self.assertGreaterEqual(p.overlap, 2*p.landing)
            for i in range(16):
                r = p.board(i)
                self.assertEqual((r.left, r.right), (WEST, "0"))
                self.assertEqual(r.data[:-38], p.data)
                old = board(i, ks)
                self.assertEqual(r.data[old.start-r.start:old.start-r.start+len(old.data)],
                                 old.data)
                self.assertEqual(r[38], 0)
                self.assertEqual(r[r.start-i-1], stock(111+r.start-i-1))
        self.assertRaises(ValueError, panel(()).board, 16)

    def test_final_and_initial_reads(self):
        a, b = replay((0,), 5), replay((0,), 11)
        self.assertEqual(a.phases, (5, 11))
        self.assertEqual(b.phases, (11, 5))
        self.assertEqual(a.reports, (EVENT,))
        self.assertEqual(b.reports, (period(0)+EVENT,))
        self.assertEqual((a.landing, a.release), (37092, 37754))
        self.assertEqual(tuple(t for t, (r, s) in enumerate(zip(a.column, b.column))
                               if r != s), a.reports+b.reports)
        self.assertEqual(replay((), 5).reports, (EVENT,))

    def test_noninjective_program(self):
        from research.tag_relay_apex.bridge.tag_relay_apex_bridge import station
        p = (("F",),)
        self.assertLess(len({station(p[0], i) for i in range(16)}), 16)
        r = replay(p, 5, following=103)
        self.assertEqual(r.phases, (5, station(p[0], 5)))
        self.assertEqual(r.reports, (EVENT,))
        self.assertEqual(len(r.column), end_time(p)+103)

    def test_custom_command(self):
        k = 0
        op = Command(period(k), lambda y, backend: install(k, y, 0, backend),
                     lambda i: turn(k, i))
        self.assertEqual(end_time((op,)), end_time((k,)))
        self.assertEqual(panel((op,)), panel((k,)))


if __name__ == "__main__":
    unittest.main()
