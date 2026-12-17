"""One-cone validation of the probe and both controlled physical debits."""

from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape.probe_machine.double_tape_probe_machine import Pair, install
from research.general.orbits.orbits import EXE


class Controller(unittest.TestCase):
    def test_width(self):
        for r in (Pair(0, 0), Pair(5, 47), Pair(4**48-1, 2)):
            self.assertEqual((r.period, r.minimum), (14306, 14))
        self.assertEqual(Pair(4**48, 0).period, 14306+142208)

    def test_reject(self):
        for series in ([], [Pair(0, -1)], [Pair(4, 0, 0)]):
            with self.assertRaises(ValueError):
                install(series)
        with self.assertRaises(ValueError):
            install([Pair(0, 0)], m=13)
        with self.assertRaises(ValueError):
            install([Pair(0, 0)], index=4)


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(),
                     "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_two_switches(self):
        series = [Pair(0, 0)]
        base = install(series, 0, 0).patch.row
        for p, u in product(range(2), repeat=2):
            x = install(series, p, u)
            changed = {i for i in range(base.start, 212) if base[i] != x.patch.row[i]}
            self.assertEqual(changed, ({10} if p else set()) | ({211} if u else set()))
            (v,) = x.observe()
            self.assertEqual(v.readings, (p, (1-p)*(1-u), (1-p)*u, p*u))
            self.assertEqual((v.x.closed, v.y.closed), (63*p*u, 63*p*u))
            self.assertEqual(x.patch.hits(), [15922] if p*u else [])

    def test_registers(self):
        for pair, amounts in ((Pair(0, 42), (63, 41)), (Pair(4**48-1, 5), (4**48-2, 5))):
            x = install([pair])
            (v,) = x.observe()
            self.assertEqual((v.x.opened, v.y.opened), (pair.x, pair.y))
            self.assertEqual((v.x.closed, v.y.closed), amounts)
            self.assertEqual(v.y.trigger, int(pair.x == 0))
            self.assertEqual(x.patch.hits(), [])

    def test_new_sample_after_identical_writes(self):
        series = [Pair(0, 0)]*2
        runs = [install(series, p, 0) for p in (0, 1)]
        a, b = (x.observe() for x in runs)
        self.assertEqual((a[0].x, a[0].y), (b[0].x, b[0].y))
        self.assertEqual((a[1].readings, b[1].readings), ((1,), (0,)))
        self.assertEqual((a[1].x.closed, b[1].x.closed), (63, 0))
        self.assertEqual([x.patch.hits() for x in runs], [[48004], []])
        self.assertEqual(install(series).observe()[1].readings, (0,))
