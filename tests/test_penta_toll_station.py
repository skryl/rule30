from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll.station.penta_toll_station import ADDR, commands, header, image, pin, replay, tap
from research.general.recurrent.recurrent import _evolve
from research.two_feedback.five.two_feedback_five import PACKETS


class StationTests(TestCase):
    def test_modes(self):
        for mode, states in ADDR.items():
            for i, s in enumerate(states):
                b = pin(mode, i)
                seq = header(mode, b)
                self.assertEqual(len(seq), 9)
                self.assertEqual(seq[0] >> 18, b)
                q = _evolve((PACKETS[s] << 19) | seq[0], 8)
                self.assertEqual((q >> 10) & 1, tap(mode, i))
                z = PACKETS[s]
                for a in seq:
                    z = _evolve((z << 19) | a, 13)
                self.assertEqual(z & 255, PACKETS[image(mode, i)])
            self.assertEqual(len({image(mode, i) for i in range(4)}), 4)
            self.assertEqual(len(commands(mode, states, 0)), 779)

    def test_input(self):
        a, b = (commands("entry", ADDR["low"], k) for k in (0, 1))
        self.assertEqual(a[0] ^ b[0], 1 << 18)
        self.assertEqual(a[1:], b[1:])


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class StationOrbitTests(TestCase):
    def test_arrival(self):
        a = replay(1)
        self.assertEqual((a.pins, a.echoes), ("10001", "01000"))
        self.assertEqual(a.flips, ((278148, -1),))
        self.assertEqual(a.alarms, (289383,))
        b = replay(1, disconnect=True)
        self.assertEqual((b.pins, b.echoes), ("10000", "01000"))
        self.assertEqual(b.alarms, ())

    def test_blank(self):
        c = replay(0, right="10110")
        self.assertEqual((c.pins, c.echoes), ("00000", "00000"))
        self.assertEqual(c.flips, ())
        self.assertEqual(c.alarms, ())
