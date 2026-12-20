from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_count import scans
from research.bobbin.relay.bobbin_relay_rail_twin_stage import (
    H, Reading, launch, measure, program,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class TestTwinStage(TestCase):
    def test_only_two_input_cells(self):
        for k in (None, 0, 2):
            base = launch(0, 0, k)
            self.assertEqual(len(base.left), 2932 if k is None else 3493)
            self.assertEqual(base.right, "0")
            for a, b in product((0, 1), repeat=2):
                row = launch(a, b, k)
                self.assertEqual((row.start, row.left, row.right), (base.start, base.left, "0"))
                self.assertEqual(int(base.data, 2) ^ int(row.data, 2), (a << 28) | (b << 11))
                self.assertEqual((row[-28], row[-11]), (1-a, 1-b))
        self.assertEqual(launch(0, 0, 1).left, launch(1, 1, 2).left)

    def test_persistent_markers(self):
        for a, b in product((0, 1), repeat=2):
            row = launch(a, b)
            for k in (0, 1, 2):
                with self.subTest(a=a, b=b, k=k):
                    self.assertEqual(measure(row, k)[1], Reading(132*k, (22+b)*k, a, b))

    def test_independent_counts_after_transfer(self):
        for a, b in product((0, 1), repeat=2):
            for k, j in ((0, 1), (1, 0), (1, 1), (2, 3)):
                with self.subTest(a=a, b=b, k=k, j=j):
                    row = launch(a, b, k)
                    expected = Reading(132*k+57+(159+a)*j, (22+b)*k+10+30*j, a, None)
                    self.assertEqual(measure(row, k, j)[1], expected)
                    if k == j == 1:
                        ray = H + program(k, j)[1] - 1
                        t = 13 + 15*348
                        _, (frame, bit) = sample(row, [(13, 13-ray, ray+1), (t, t-ray, 1)])
                        self.assertEqual(int(bit), a)
                        self.assertEqual(scans(int(frame, 2), ray+1, 15*62+1) >> ray, 1-b)

    def test_arbitrary_continuation_and_reference(self):
        row = launch(1, 0, 1)
        alt = Row(row.data, row.start, "10011")
        self.assertEqual(measure(alt, 1, 0)[1], measure(row, 1, 0, "python")[1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            launch(1, 2)
        with self.assertRaises(ValueError):
            launch(0, 1, -1)
        with self.assertRaises(ValueError):
            program(1, -1)
        with self.assertRaisesRegex(ValueError, "stock"):
            measure(launch(1, 1), 1, 1)
