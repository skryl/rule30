import unittest

from research.forward_loom.wheel.forward_loom_wheel import install, replay, WORDS, PACKETS, PORT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class WheelTests(unittest.TestCase):
    def test_emission(self):
        for old in (0, 1):
            for bit in (0, 1):
                for ext in ("00", "01", "10", "11", "1010100110001"):
                    result = replay(old, bit, extension=ext, controls=True)
                    expected = (old, 1-bit, f"{old}{bit}", f"{old}{1-bit}")
                    self.assertEqual((result.old, result.active_low, result.stored,
                                      result.if_changed), expected)
                    scalar = replay(old, bit, "python", extension=ext, controls=True)
                    self.assertEqual(result.routed, scalar.routed)

    def test_every_arrival(self):
        for old in (0, 1):
            for suffix in range(128):
                data = f"{WORDS[old] | (suffix << 23):030b}"[::-1]
                name, (packet,) = sample(Row(data, -11), [(11, 0, 8)], "python")
                self.assertEqual(int(packet[::-1], 2), PACKETS[2*old+1-(suffix & 1)])

    def test_common_lower(self):
        for tail in ("", "1110101", "1100101010010010"*20):
            boards = [install(i, b, tail=tail) for i in (0, 1) for b in (0, 1)]
            self.assertEqual(len({x.data[:PORT+11-x.start] for x in boards}), 1)

    def test_bad_input(self):
        for a in ((0, 2), (3, 0), (0, 0, "1"), (0, 1, "bad"), (0, 1, "10", "bad")):
            with self.assertRaises(ValueError):
                install(*a)
