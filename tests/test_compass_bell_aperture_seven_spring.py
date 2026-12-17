import unittest

from research.compass_bell.seven_spring.compass_bell_aperture_seven_spring import cut, east, replay, west
from research.compass_bell.seven_twist.compass_bell_aperture_seven_twist import GLYPHS, TABLE
from research.general.orbits.orbits import rewind, sample


class MovingProbes(unittest.TestCase):
    def test_closure(self):
        for g in TABLE:
            a = west(g, 1000)
            self.assertEqual(a, west(g, 2200)[-1000:])
            outer = f"{0x35DE:015b}"[::-1]*3
            pulses = "0111111"*40
            m = rewind(pulses, a[::-1], 850, "python")+outer+f"{GLYPHS[g]:030b}"[::-1]
            z = rewind(pulses, m[::-1], 925, "python")+outer+f"{GLYPHS['I']:030b}"[::-1]
            self.assertEqual(a, z)
        self.assertEqual((east(0)[2], east(1)[2]), ("0", "1"))

    def test_ordinary(self):
        for g in TABLE:
            for b in (0, 1):
                states = replay("0"*10, g, b)
                self.assertEqual(states[0], str(b))
                self.assertEqual(states[1:], "".join(TABLE[g][int(d)] for d in states[:-1]))

    def test_edits(self):
        self.assertEqual(replay("1111111111"), "00000000000")
        self.assertEqual(replay("1111111111", "I"), "01010101010")
        for b in (0, 1):
            row = cut("X", b, 8)
            probes = [(560*n+28, -1-150*n, 1) for n in range(8)]
            for k in (0, 1, 4, 6):
                _, raw = sample(row, probes, "python", flip=probes[k][:2])
                self.assertEqual("".join(raw), replay("0"*k+"1"+"0"*(7-k), "X", b)[:-1])


if __name__ == "__main__":
    unittest.main()
