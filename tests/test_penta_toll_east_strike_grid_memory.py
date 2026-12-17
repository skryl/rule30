"""Physical one-bit memory and history-sensitive admission."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll_east.strike_grid_memory.penta_toll_east_strike_grid_memory import (
    ECHO, MUTE, PAIRED_FACE, Slot, cards, latch, program, recover_face, replay, route,
)


class StrikeGridMemory(unittest.TestCase):
    def test_face(self):
        self.assertEqual(recover_face(), PAIRED_FACE)

    def test_program(self):
        self.assertEqual(program(2, "10", 2), ((4, 12), (4, 10), (4, 10), (1, 6))*2)
        for args in ((1, "012"), (-1,), (1, "00", 0)):
            with self.assertRaises(ValueError):
                program(*args)
        with self.assertRaises(ValueError):
            cards(6, 0)
        with self.assertRaises(ValueError):
            cards(MUTE, 16)
        with self.assertRaises(ValueError):
            cards(MUTE, 10, inverted=True)
        with self.assertRaises(ValueError):
            replay("x")

    def test_all_commands(self):
        for s in range(6):
            for m in range(16):
                for i in range(4):
                    with self.subTest(select=s, mask=m, packet=i):
                        first, second, last = route(s, m, i)
                        value = bool((m >> i) & 1)
                        self.assertEqual(first == 0, value if s == ECHO else i == s)
                        mark = i == (3 if s == MUTE else s)
                        self.assertEqual(second == 0, value if s == ECHO else mark)
                        self.assertEqual(last, 2 if value else 4)
                        if s == ECHO:
                            a, b, c = route(s, m, i, inverted=True)
                            self.assertEqual(a == 0, not value)
                            self.assertEqual(b == 0, not value)
                            self.assertEqual(c, last)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_history(self):
        high = Slot(1, 1, 1, True, True, 0)
        self.assertEqual(replay("0000011", scan=True)[1],
                         (Slot(0, 1, 0, False, False, 1), high))
        self.assertEqual(replay("")[1],
                         (Slot(0, 0, 0, False, False, 0), Slot(0, 1, 0, False, False, 1)))
        self.assertEqual(replay("0000011", initial=1, scan=True)[1],
                         (Slot(1, 1, 0, False, True, 1), high))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_latched_output(self):
        pair = (latch(5), latch(6))
        on = (Slot(0, 1, 1, True, True, 1), Slot(1, 0, 1, True, True, 1))
        self.assertEqual(replay("1001"*500, pair, scan=True)[1], on)
        self.assertEqual(replay("", pair, scan=True, east=True)[1], on)
        off = Slot(0, 0, 0, False, False, 0)
        self.assertEqual(replay("0000011", pair, east=True)[1], (off, off))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_paired_admission(self):
        # A raw first high is insufficient. The extra bit decides the grant.
        cmd = (latch(5),)
        self.assertEqual(replay("", cmd, paired=True)[1],
                         (Slot(0, 1, 1, True, True, 1, 1, 0),))
        self.assertEqual(replay("11001", cmd, paired=True, scan=True)[1],
                         (Slot(0, 1, 0, False, False, 0, 1, 1),))
        self.assertEqual(replay(("101001"*22)[:128], cmd, paired=True)[1],
                         (Slot(0, 1, 1, True, True, 1, 0, 0),))
        self.assertEqual(replay("0000011", cmd, initial=1, paired=True)[1],
                         (Slot(1, 0, 1, True, True, 1, 1, 0),))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_heartbeat(self):
        # Start the program at phase 4, then arm and hold. Change just site 9.
        commands = (latch(4), latch(5), latch(6))
        stop = replay("0000011", commands, heartbeat=True, scan=True)[1]
        live = replay("0100011", commands, heartbeat=True, scan=True)[1]
        self.assertEqual(tuple(s.primary for s in stop), (True, False, False))
        self.assertEqual(tuple(s.primary for s in live), (True, True, True))
        self.assertEqual(stop[1], Slot(0, 1, 0, False, False, 1, 0, 0))
        self.assertEqual(live[1], Slot(0, 1, 1, True, True, 0, 1, 1))
        self.assertEqual(stop[2], Slot(1, 0, 0, False, False, 1))


if __name__ == "__main__":
    unittest.main()
