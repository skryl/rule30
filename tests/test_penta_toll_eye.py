from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll.eye.penta_toll_eye import MESSAGES, PACKETS, STATES, replay
from research.penta_toll.station.penta_toll_station import CLOCK
from research.general.recurrent.recurrent import _evolve


class EyeTests(TestCase):
    def test_normalization(self):
        for i, w in enumerate(MESSAGES):
            for command in (212580,) + (CLOCK,)*14:
                w = _evolve((w << 19) | command, 13)
            self.assertEqual(w & 255, PACKETS[STATES[i]])
            self.assertEqual((w >> 4) & 1, i % 2)
            self.assertEqual((w >> 5) & 1, i // 2)


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class EyeOrbitTests(TestCase):
    def test_two_contacts(self):
        for q in (0, 1):
            for east in (0, 1):
                result = replay(q, east, count=2)
                self.assertEqual(result.phases, str(q)+str(east))
                self.assertEqual(result.pickups, str(q ^ east)+"1")
                self.assertEqual(result.alarms, (219846,) if not east else (() if q else (80772,)))
