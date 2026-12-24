"""Check consecutive counter resets using forward samples of the original seed."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_bundle_chain_digits as digits
from research.bobbin.relay import bobbin_relay_rail_twin_gated_bundle_chain_flow as flow


class DigitsTest(unittest.TestCase):
    def test_read_again(self):
        row = flow.machine(2, 1)
        v, u = digits.visits(row, 2, 2)
        self.assertEqual((v.stage, v.lag, v.digit), (2, 1, 1))
        self.assertEqual(v.exit, digits.Port(154230, -71892))
        self.assertEqual(u.entry, v.exit)
        self.assertEqual((u.stage, u.lag, u.digit), (0, 0, 0))
        self.assertEqual(u.exit, digits.Port(205635, -95997))

    def test_joint_light_cone(self):
        p = digits.Port()
        q = digits.Port(154230, -71892)
        a = digits.Visit(p, 3, 0, 0, q)
        b = digits.Visit(q, 2, 1, 1, digits.Port(308460, -144192))
        self.assertEqual(digits.replay(flow.machine(2, 2), 2, [a, b], 3)[1], (2, 1, 0))

    def test_zero_never_expires(self):
        row = flow.machine(1, 0)
        records = tuple(digits.visits(row, 1, 2))
        self.assertEqual([v.digit for v in records], [0, 0])
        self.assertEqual(digits.replay(row, 1, records, 0)[1], (0, 0, 0))

    def test_unit_divisor(self):
        row = flow.machine(1, 1)
        record, = digits.visits(row, 1, 1)
        self.assertEqual(record.stage, 2)
        self.assertEqual(digits.replay(row, 1, [record], 1)[1], (1, 1))

    def test_inconsistent_events(self):
        p = digits.Port()
        a = digits.Visit(p, 0, 0, 0, digits.advance(p, 2, 0, 0))
        row = flow.machine(2, 1)
        with self.assertRaisesRegex(ValueError, "physical cells"):
            digits.replay(row, 2, [a], 1)
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            digits.replay(row, 2, [a._replace(digit=1)], 1)
        with self.assertRaises(ValueError):
            digits.advance(p, 2, 0, 2)
        with self.assertRaises(ValueError):
            next(digits.visits(row, 2, -1))


if __name__ == "__main__":
    unittest.main()
