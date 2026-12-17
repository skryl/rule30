from unittest import TestCase, skipUnless

from research.copper_guard.march.copper_guard_march import replay
from research.copper_guard.retry.copper_guard_retry import DELTA, FLAG, HEADER, P, calibrated, check, native_input
from research.general.orbits.orbits import EXE


class TestGuardRetry(TestCase):
    def test_trains(self):
        for n in range(15):
            a = check(n)
            self.assertEqual(a.k, 28+8*n)
            self.assertEqual(a.missed, tuple(range(20, a.k, 4)))
            self.assertEqual(a.tape, FLAG*(3+2*n))
            self.assertLess(a.earlier, a.tick)
            self.assertEqual(a.source, 31+41*(a.tick+1))
            self.assertEqual(a.due, 130*a.tick+201)
        a = check(0)
        self.assertEqual((a.tick, a.due), (807199862305325056, 104935982099692257481))

    def test_clock(self):
        self.assertEqual(HEADER, FLAG*3+"00001000"+FLAG*2)
        self.assertEqual(P, 1 << 18)
        self.assertEqual(DELTA, 15 << 13)
        self.assertEqual(native_input().split()[:2], [str(1 << 31), "8"])

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_short_terminal_cone(self):
        for edit in (False, True):
            for contact in (2, 3, 22, 23):
                expected = () if (contact & 1) ^ edit else (330,)
                self.assertEqual(replay(contact, edit=edit)[1], expected)

    def test_input_validation(self):
        with self.assertRaises(ValueError):
            check(-1)
        with self.assertRaises(ValueError):
            calibrated("0 1 2")
