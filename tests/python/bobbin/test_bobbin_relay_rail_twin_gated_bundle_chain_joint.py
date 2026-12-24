"""Joint register test at a common lattice, including overshoot."""

from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_joint import (
    PLUS, SPAN, data, encode, position, replay, two_bits,
)


class TestJoint(TestCase):
    def test_plate(self):
        # The full pulse restores both rays. Markers have only nine known trits.
        self.assertEqual(two_bits("212012121212020"), (0, 0, PLUS & 3))
        self.assertEqual(two_bits("012200212")[:2], (0, 1))
        self.assertEqual(two_bits("012201212")[:2], (1, 0))

    def test_data(self):
        # At fixed front and prefix width only the number of occupied
        # western records changes.
        self.assertEqual(data(0, 0), data(0, 8))
        self.assertEqual(data(4, 7), data(4, 28))
        a, b = encode(0, 0), encode(0, 8)
        self.assertEqual(a.left, b.left)
        self.assertEqual(a.right, b.right)
        self.assertEqual(len(a.left), SPAN)
        self.assertEqual(len(b.data)-len(a.data), 8*SPAN)
        self.assertEqual(position(0, 0), (292, 292))
        self.assertEqual(position(0, 8), (119092, -55276))

    def test_boundaries(self):
        for i, j in [(-1, 0), (1, -1)]:
            with self.assertRaises(ValueError):
                data(i, j)
            with self.assertRaises(ValueError):
                position(i, j)
        with self.assertRaises(ValueError):
            replay(0, 1, 0)


if __name__ == "__main__":
    main()
