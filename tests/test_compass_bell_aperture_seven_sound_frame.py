import unittest

from research.compass_bell_seven_sound.frame import compass_bell_aperture_seven_sound_frame as frame


class FrameTests(unittest.TestCase):
    def test_every_prefix(self):
        entries = frame.family(3, 1)
        self.assertEqual({a.index for a in entries}, {311})
        self.assertEqual({a.stride.bit_length() for a in entries}, {637})
        self.assertEqual(len({a.launch for a in entries}), 8)
        self.assertEqual(len({a.first for a in entries}), 8)
        self.assertEqual(len({a.high for a in entries}), 1)
        self.assertEqual(len({a.ray for a in entries}), 1)
        self.assertEqual(len({a.epoch for a in entries}), 1)

    def test_admissible_body_sizes(self):
        for n in (0, 1, 2, 3, 7, 11, 15):
            a = frame.calendar("", n)
            b = frame.calendar("010", n)
            self.assertEqual(b.index, a.index+42)
            self.assertEqual(b.high[0], a.high[0] << 126)
            self.assertEqual(b.high[1], a.high[1] << 126)
            self.assertEqual(b.stride, a.stride)

    def test_one_cell(self):
        self.assertEqual(frame.example(0x5A3), [70479, None, 68269, None])

    def test_validation(self):
        for p, n in [(-1, 0), (1, -1)]:
            with self.assertRaises(ValueError):
                frame.family(p, n)
        with self.assertRaises(ValueError):
            frame.example(-1)


if __name__ == "__main__":
    unittest.main()
