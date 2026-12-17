import unittest

from research.compass_bell_seven_sound.later import compass_bell_aperture_seven_sound_later as later


class LaterTests(unittest.TestCase):
    def test_common_read(self):
        entries = later.family(3, 1)
        self.assertEqual(len({a.launch for a in entries}), 8)
        self.assertEqual({a.index for a in entries}, {311})
        self.assertEqual(len({a.stop for a in entries}), 1)
        self.assertEqual({a.overhead for a in entries}, {637})
        self.assertEqual({a.read.bit_length() for a in entries}, {1001})

    def test_length_independent_bound(self):
        for n in (0, 1, 2, 3, 7):
            a = later.calendar("", n)
            b = later.calendar("10010", n)
            self.assertEqual(a.overhead, b.overhead)
            self.assertEqual(b.index, a.index+70)

    def test_actual_moving_tap(self):
        counts = later.toy()
        self.assertEqual(sum(counts.values()), 256)
        self.assertEqual(counts[1], 64)

    def test_actual_compensation(self):
        self.assertEqual(later.intervention(9, 0x1F82), [50, 56, 53, 38, 38, 38, 20, 21, 26, 1])
        for t in (1, 2, 6, 13):
            for upper in (0, 0xAA, 0xDEADBEEF, (1 << 73)-1):
                self.assertEqual(later.intervention(t, upper)[-1], 1)

    def test_validation(self):
        with self.assertRaises(ValueError):
            later.intervention(0, 1)
        with self.assertRaises(ValueError):
            later.family(-1, 0)


if __name__ == "__main__":
    unittest.main()
