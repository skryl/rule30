"""Raw cone checks of the geometric probe and its mounted arithmetic."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.compass.overview.compass import stock
from research.double_relay.guard.double_relay_guard import _border
from research.double_tape.dispatch_loop.double_tape_dispatch_loop import _material
from research.double_tape.infinite.double_tape_infinite import block
from research.double_tape.probe_distance.double_tape_probe_distance import GAP, control, countdown, read
from research.double_tape.probe_machine.double_tape_probe_machine import Pair
from research.general.orbits.orbits import EXE
from research.general.packets.relay import packed


class Distance(unittest.TestCase):
    def test_single_marker(self):
        for n in (0, 1, 2):
            a, b = [countdown(p, n) for p in (0, 1)]
            self.assertEqual({j for j in range(-2, 11) if a[j] != b[j]}, {10})
            self.assertEqual(a.data[13:], b.data[13:])
            self.assertEqual({j for j in range(11, 111+GAP*n)
                              if a[j] != stock(j-16)}, {14+GAP*n})

    def test_padding_edge(self):
        for n in (1, 6, 53, 279):
            edge = "".join(_border(block(i), 8) for i in reversed(range(n)))
            self.assertEqual(_border(packed(_material(n)), 8*n), edge)

    def test_validation(self):
        for p, n in ((2, 2), (0, -1)):
            with self.assertRaises(ValueError):
                countdown(p, n)
        with self.assertRaises(ValueError):
            control(0, Pair(0, 0), 0, 2)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_positive_then_zero(self):
        for p in (0, 1):
            for n, tail in ((0, "01"), (1, None), (2, "1101")):
                x = countdown(p, n, left="101", tail=tail)
                self.assertEqual(read(x, n), ((p, 1, p),)*n+((p, 0, 1-p),))

    @unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(),
                         "build orbit_fast and preload_fast")
    def test_fixed_alarm(self):
        a, b = [control(0, Pair(0, 0), 0, p) for p in (0, 1)]
        self.assertEqual(a.row.start, b.row.start)
        changed = {a.row.start+i for i, (x, y) in enumerate(zip(a.row.data, b.row.data))
                   if x != y}
        self.assertEqual(changed, {b.switch})
        self.assertEqual(b.date, 206402)
        for p, g in enumerate((a, b)):
            visits, writes, hit = g.observe()
            self.assertEqual(visits, ((0, 1-p, p),))
            self.assertEqual(tuple(w.closed for w in writes), (63*p, 63*p))
            self.assertEqual(hit, bool(p))
        self.assertEqual(b.first_test()[1], b.date)
