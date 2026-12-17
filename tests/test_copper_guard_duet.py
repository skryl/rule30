import unittest

from research.copper_guard.duet.copper_guard_duet import outlet


class DuetOutlet(unittest.TestCase):
    def test_states(self):
        for i in range(4):
            for extra in (0, 0x12345):
                expected = "00001" if i & 1 else "00110"
                self.assertEqual(outlet([], i, extra)[1:], (i, expected))

    def test_train(self):
        maps = ["2302", "3102", "1023"]
        for i in (0, 1):
            result = outlet(maps, i, 0x5AF)
            self.assertEqual(result[1:], outlet(maps, i, 0x5AF, "python")[1:])
