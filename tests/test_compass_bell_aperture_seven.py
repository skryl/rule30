from unittest import TestCase

from research.compass_bell.seven.compass_bell_aperture_seven import encode, instructions, replay


class TestBellApertureSeven(TestCase):
    def test_header(self):
        self.assertEqual(encode(0).data, "01000111000")
        for data in range(128):
            command = data & 7
            row = replay(data, 1, "python")
            self.assertEqual(row.first, 21 if command in (2, 4, 6) else None)

    def test_variable_arrival(self):
        for data, first in enumerate((126, 266, 21, 266, 21, 266, 21, 147)):
            self.assertEqual(replay(data, backend="python").first, first)
        r = replay(518777, backend="python")
        self.assertEqual((r.samples, r.suppressed, r.first), (528, 298, 3710))

    def test_veto(self):
        for i, x in enumerate(instructions(19, 128)):
            command = (x >> 11) & 7
            if command >= 2:
                t = replay(19, backend="python", edit=i)
                self.assertEqual(t.first, 7*i+21 if command & 1 else None)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(1, edit=0)
        with self.assertRaises(ValueError):
            replay(-1)
        with self.assertRaises(ValueError):
            replay(0, 0)
