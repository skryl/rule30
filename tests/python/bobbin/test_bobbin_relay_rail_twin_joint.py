from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail import move
from research.bobbin.relay.bobbin_relay_rail_count import scans
from research.bobbin.relay.bobbin_relay_rail_twin_joint import (
    CUT, DISPATCH, PLATE, PULSE, RAY, Run, boundary, launch, replay, trits,
)
from research.general.rule30.rule30 import Row


class TestTwinJoint(TestCase):
    def test_both_counters(self):
        for a, b in product((0, 1), repeat=2):
            with self.subTest(a=a, b=b):
                row = launch(a, b)
                _, result = replay(row)
                self.assertEqual(result, Run(84+a, 12+b, a, f"{b}{a}", b, 1-a*b))
                frame = move(int(row.data, 2), 11) % (1 << CUT)
                self.assertEqual(frame >> 56, PLATE)
                self.assertTrue(trits(frame, 56, 14).startswith(DISPATCH + ("0" if b else "210")))
                # An independent horizontal inverse scan to the rear reference.
                self.assertEqual(scans(frame, CUT, 181) >> RAY, 1-b)

    def test_single_cell_inputs(self):
        base = launch(0, 0)
        for a, b in product((0, 1), repeat=2):
            row = launch(a, b)
            self.assertEqual(int(base.data, 2) ^ int(row.data, 2), (a << 38) | (b << 41))
            self.assertEqual((row[-38], row[-41]), (1-a, 1-b))
            self.assertEqual((row.left, row.right), ("0", "0"))

    def test_other_suffix_and_python_runner(self):
        row = launch(0, 1)
        alt = Row(row.data, row.start, "100101")
        self.assertEqual(replay(alt)[1], replay(row, "python")[1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            launch(1, 2)
        with self.assertRaisesRegex(ValueError, "boundary"):
            boundary(PULSE*10, PULSE, "2")
        with self.assertRaisesRegex(ValueError, "plate"):
            replay(Row("0", 0))
