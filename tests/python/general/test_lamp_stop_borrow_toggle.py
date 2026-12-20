"""Physical register, independent command cells and all-time detector."""

import random
import unittest

from research.general.lamp_stop import borrow_toggle as toggle
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Toggle(unittest.TestCase):
    def check_run(self, ops, state, **kwargs):
        outcome = toggle.replay(ops, state, **kwargs)
        self.assertEqual(outcome.operands, ops)
        self.assertEqual(outcome.register[0], str(state))
        hits = []
        for n, op in enumerate(ops):
            total = state+int(op)
            state = total % 2
            self.assertEqual(outcome.register[n+1], str(state))
            self.assertEqual(outcome.carries[n], str(total//2))
            if total == 2:
                hits.append(96*n+24)
        self.assertEqual(outcome.reports, tuple(hits))

    def test_common_supply(self):
        for word in ("", "1", "0101"):
            a, b = (toggle.install(word, state) for state in (0, 1))
            self.assertEqual(a.start, -23-96*len(word))
            self.assertEqual(a.data[:-24], b.data[:-24])
            self.assertEqual((a[-19], b[-19]), (0, 1))

    def test_register(self):
        self.check_run("", 1)
        for s in (0, 1):
            self.check_run("101", s, backend="python", east="11010")
            self.check_run("01011001", s, east="111000110010")

    def test_live_choice(self):
        ops = "01011001"
        first = toggle.replay(ops, 1)
        opposite = toggle.replay(ops, 0)
        switched = toggle.replay(ops, 1, flip=(142, -10))
        self.assertEqual(switched.register, first.register[:2]+opposite.register[2:])
        self.assertEqual(switched.carries, opposite.carries)
        self.assertEqual(switched.operands, ops)
        self.assertEqual(switched.reports, (120, 312, 696))

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_late_signal(self):
        mixed = "".join(random.Random(668).choices("01", k=64))
        self.check_run("1"+"0"*32+mixed, 0, east="001001010110")

    def test_invalid(self):
        with self.assertRaises(ValueError):
            toggle.install("1x")
        with self.assertRaises(ValueError):
            toggle.install("0", 2)
