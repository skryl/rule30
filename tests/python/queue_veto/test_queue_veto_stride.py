"""Exhaust small strips and check the extremal spacing cases."""
from unittest import TestCase

from research.queue_veto.dual.queue_veto_dual import PINS
from research.queue_veto.stride.queue_veto_stride import check, survey, tile, traces


class Stride(TestCase):
    def test_blank(self):
        self.assertEqual(survey(10, (0,)), {(2, True): 704})
        self.assertEqual(survey(10, (0, 0)), {(2, True): 704})

    def test_periodic(self):
        self.assertEqual(survey(10, tile()), {(1, True): 488, (2, False): 304})
        self.assertEqual(survey(10, tile()*2), {(2, False): 304})

    def test_geometry(self):
        for label, pin in PINS.items():
            n = len(label)-1
            self.assertLessEqual(8*n+7, (1-pin)//2)

    def test_limits(self):
        self.assertEqual(check([9, 8, 6, 4, 2, 1], 4), {(4, True): 1})
        for path in ([8, 7, 6], [9, 8, 6, 4, 3], [10, 9, 7, 5, 3, 1]):
            with self.assertRaises(AssertionError):
                check(path, 4)

    def test_invalid(self):
        for width, drive in ((0, tile()), (1, ()), (1, (4,))):
            with self.assertRaises(ValueError):
                traces(width, drive)
