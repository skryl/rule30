import unittest

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import (
    BREAK, NORMAL, PULSE, Record, fuel, install, replay,
)


class Sound(unittest.TestCase):
    def test_clock(self):
        phases = tuple(f"{v:04b}"[::-1] for v in NORMAL)
        self.assertEqual(phases, tuple(
            "1110 0001 1011 1010 0011 0110 0101 1101 1001 0111 1100 1010 0011".split()))
        self.assertEqual(NORMAL[0], PULSE)
        self.assertEqual(NORMAL.count(PULSE), 1)
        self.assertNotIn(BREAK, NORMAL)
        self.assertEqual(NORMAL[12] ^ BREAK, 8)

    def test_data(self):
        self.assertEqual((fuel(0), fuel(1)), (0x50BAAF7200151329C, 0x50EC2F7200151329C))
        self.assertEqual(replay(0, 1, 1), (Record(0, 88, 1131, 1143, 1143),))

    def test_single_bit_gate(self):
        for b in (0, 1):
            baseline = install(2, b, 2, 1)
            self.assertEqual(install(2, b, 8, 1), baseline)
            for n in range(2):
                self.assertEqual(install(2, b, n, 1) ^ baseline, 1 << (533*(1+n)+252))

    def test_wave(self):
        self.assertEqual(replay(1, 1, 4), (
            Record(0, 217, 2808, 2820, 2820),
            Record(-533, 346, 4485, 4497, 4497),
            Record(-1066, 475, 6162, 6174, 6174),
            Record(-1599, 604, 7839, 7851, 7851),
        ))

    def test_quiet(self):
        for m, b, n in ((2, 1, 1), (1, 0, 1), (1, 0, 0)):
            for point in replay(m, b, guard=n):
                self.assertEqual(point[2:], (None, None, None))
                self.assertGreater(point.pulses, 300)

    def test_diagnostic(self):
        self.assertEqual([x.alarm for x in replay(1, 1, 3, edit_write=True)], [None]*3)
        self.assertEqual([x.alarm for x in replay(1, 1, 3, edit_pin=1)], [2820, None, None])


if __name__ == "__main__":
    unittest.main()
