"""Check the distinction between a width-derived verification and the cell test."""

import unittest

from research.general.rule60_control.rule60_control import (
    accepts, proposal, seed, tick, zero_block,
)


class Rule60Control(unittest.TestCase):
    def test_local_rule(self):
        for row in range(1, 128, 2):
            # Physical order from left to right with one blank at each end.
            padded = "0" + bin(row)[2:] + "0"
            evolved = "".join("1" if left != center else "0"
                              for left, center in zip(padded, padded[1:]))
            self.assertEqual(int(evolved, 2), tick(row))

    def test_cell_identity(self):
        for index in range(7):
            row = seed(index)
            for t in range(512):
                m, _ = proposal(row.bit_length())
                self.assertEqual(zero_block(row, 1 << m), m == index, (index, t))
                row = tick(row)

    def test_padding_repeats_a_candidate(self):
        for m in range(5):
            for h in range(5):
                for r in range(12):
                    q = ((2 * r + 1) << h) - 1
                    width = 1 + ((2 * q + 1) << m)
                    self.assertEqual(proposal(width), (m, h))

    def test_width_and_verifier_are_independent_requirements(self):
        self.assertFalse(accepts(0, lambda *_: True))
        self.assertFalse(accepts(1, lambda *_: True))
        self.assertFalse(accepts(seed(2), lambda *_: True))  # block too long
        # W = 65541 gives budget 4 and the candidate (2, 0).
        for i, bits in [(1, "10101"), (2, "10000"), (3, "10001")]:
            row = seed(i)
            for _ in range(65541 - row.bit_length()):
                row = tick(row)
            self.assertEqual(format(row & 31, "05b")[::-1], bits)
            self.assertEqual(accepts(row, lambda m, h: (m, h) == (2, 0)), i == 2)
            self.assertFalse(accepts(row, lambda *_: False))
