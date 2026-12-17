import unittest

from research.general.orbits.orbits import EXE
from research.penta_toll_east.overview.penta_toll_east import replay
from research.penta_toll.station.penta_toll_station import PERIOD
from research.general.recurrent.recurrent import _evolve


class EastTests(unittest.TestCase):
    def test_local_gate(self):
        for u in range(8):
            raw = u & 1 and bool(u & 6)
            self.assertEqual(_evolve(2 | (u << 2), 2) & 1, raw)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast preload_fast")
    def test_emissions_after_reset(self):
        for n in (1, 2):
            for b in (0, 1):
                for flip in (None, (8, -1)):
                    result = replay("0"*(n-1)+"1", b, flip=flip)
                    expected = b ^ int(flip is not None)
                    self.assertEqual(result.states, (3+b,)+(2,)*(n-1)+(3+expected,))
                    self.assertEqual(result.emitted, str(b)+"0"*(n-1)+str(expected))
                    self.assertEqual(int(result.raw[-1]), expected)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast preload_fast")
    def test_eastern_intervention(self):
        for b in (0, 1):
            on = replay("1", b, flip=(69106, 168))
            self.assertEqual(on.states[-1], 3+(1-b))
            off = replay("0", b, flip=(69106, 168))
            self.assertEqual(off.states[-1], 2)
            normal = replay("1", b, direct=False)
            self.assertEqual(normal.states[-1], 2*b)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast preload_fast")
    def test_enabled_again(self):
        for b in (0, 1):
            trace = replay("11", b)
            self.assertEqual(trace.emitted[1:], trace.raw)
            later = replay("11", b, flip=(PERIOD+69106, 168))
            self.assertEqual(later.emitted[:2], trace.emitted[:2])
