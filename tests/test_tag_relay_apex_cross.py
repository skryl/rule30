import unittest

from branch import INVERSE_EXE
from orbits import EXE
from tag_relay_apex_cross import replay
from tag_relay_apex_cross_land import ARRIVE
from tag_relay_apex_cross_message import DELAY, MESSAGES, clock, inspect


class ApexCross(unittest.TestCase):
    def test_widths(self):
        self.assertEqual(len({word & 255 for word in MESSAGES}), 16)
        for i, delay in enumerate(DELAY):
            trace, width, value, _ = inspect(delay)
            self.assertEqual((trace, value), (clock(), MESSAGES[i]))
            self.assertGreaterEqual(width, 38)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_handoff(self):
        for i in range(16):
            _, delay, output, _ = replay(i, "011011001", 2, left="10101", right="0111")
            self.assertEqual((delay, output), (DELAY[i], (ARRIVE[i]+2) % 16))
