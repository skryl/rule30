from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom.wheel_run.forward_loom_wheel_run import (
    ADMIT, CHILD, INJECT, PACKETS, PERIOD, PORT, _flight, _word, board,
    packed_west, replay, windows,
)
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


class WheelRunTests(unittest.TestCase):
    def test_schedule(self):
        points = tuple(windows(2))
        self.assertIn((ADMIT, 16845, 24), points)
        self.assertIn((PERIOD+ADMIT, 16845, 24), points)
        self.assertEqual(points[-1], (2*PERIOD+CHILD, 1733, 1))
        self.assertEqual(points[-1][0], 429575)

    def test_small_flight(self):
        tail = "110010101"*9
        west = _flight(24, INJECT, tail, "python")
        for i, packet in enumerate(PACKETS):
            x = Row(west+_word(packet, 8), -len(west), right="1101")
            _, (out,) = sample(x, [(1686, -999-len(tail), len(tail)+8)], "python")
            self.assertEqual(out, tail+_word(PACKETS[INJECT[i]], 8))

    @unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(),
                         "make preload_fast orbit_fast for the full 429575-tick run")
    def test_whole_orbit(self):
        first, data = packed_west()
        self.assertEqual((first, len(data)), (-436129, 56624))
        west = f"{int.from_bytes(data, 'little'):0{PORT-first}b}"[::-1]
        for q, b in product((0, 1), repeat=2):
            self.assertEqual(board(q, b).data, west+_word(PACKETS[2*q+b], 8))
        raw = replay(1, 0)
        changed = replay(1, 0, flip=0)
        self.assertEqual(raw.packets, ("10", "00", "00"))
        self.assertEqual(changed.packets, ("10", "01", "10"))
        self.assertEqual(raw.detector, (False, True))
        self.assertEqual(changed.detector, (False, False))
        self.assertEqual(raw.children, (1, 0, 0))
        self.assertEqual(changed.children, (1, 0, 1))
        self.assertEqual(raw.active_low, changed.active_low)
        self.assertEqual(raw.samples[:11], changed.samples[:11])

    def test_rejects(self):
        for args in ((-1, 1), (1, 2), (0, 1, (0, 2))):
            with self.assertRaises(ValueError):
                board(*args)
        with self.assertRaises(ValueError):
            replay(1, 0, flip=2)
