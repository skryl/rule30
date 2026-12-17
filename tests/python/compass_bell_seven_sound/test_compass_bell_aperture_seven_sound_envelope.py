import unittest

from research.compass_bell_seven_sound.envelope.compass_bell_aperture_seven_sound_envelope import calibration, check, extend, tide
from research.general.rule30.rule30 import Program
from research.general.sparse_tag.sparse_tag import PROGRAM, U


class EnvelopeTests(unittest.TestCase):
    def test_extension(self):
        revised = extend(PROGRAM, 3)
        self.assertEqual(revised.rules[3], U)
        self.assertEqual([i for i, z in enumerate(zip(PROGRAM.rules, revised.rules))
                          if z[0] != z[1]], [3])

    def test_both_orders(self):
        p = Program(("1", "01", ""))
        for negative, backwards in (("010", True), ("0001", False)):
            self.assertEqual(calibration("110", negative, 5)[0], backwards)
            window = check(p, 2, "110", negative, 5)
            self.assertEqual(window.tape, "11")
            self.assertGreater(window.first, window.start)
            self.assertLess(window.last_checked, window.end)

    def test_tide(self):
        results = list(tide("010", 3))
        self.assertEqual([r.index for r in results], [577, 647, 773, 1011])
        for r in results:
            self.assertEqual(r.period, 1 << 35)
            self.assertEqual(r.last_checked-r.first, 1677*r.start)
            self.assertLess(r.last_checked, r.end)

    def test_arbitrary_negative_length(self):
        reverse, stride, odd = calibration("1", "1"+"0"*1000, 2)
        self.assertFalse(reverse)
        self.assertGreater(stride, 0)
        self.assertEqual(odd % 2, 1)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            calibration("1", "1", 2)
        with self.assertRaises(ValueError):
            calibration("10", "0", 2)
        with self.assertRaises(AssertionError):
            check(Program(("1", "01", "")), 2, "010", "110", 5)


if __name__ == "__main__":
    unittest.main()
