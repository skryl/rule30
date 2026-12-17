from itertools import product
from unittest import TestCase

from research.copper.weft_pulse.copper_weft_pulse import onset, replay
from research.forward_loom.switch.forward_loom_switch import encode
from research.general.orbits.orbits import sample


class TestWeftPulse(TestCase):
    def test_lag(self):
        self.assertEqual(onset("0"+"1"*11+"0"), 12)
        self.assertIsNone(onset("0"+"1"*10+"0"))
        self.assertIsNone(onset("1"*11+"00"))
        self.assertEqual(replay("", "", "python")[1], 15)

    def test_switch(self):
        for op, state in product("smc", range(3)):
            row = encode(op, state, through=5460)
            _, trace = sample(row, ((t, 2, 1) for t in range(5461)))
            expected = (op, state) in (("s", 1), ("c", 2))
            self.assertEqual(onset(trace), 5449 if expected else None)
