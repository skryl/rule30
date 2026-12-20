from itertools import product
import unittest

from research.bobbin.relay.bobbin_relay_rail_hidden import hidden


class Hidden(unittest.TestCase):
    def test_overwritten(self):
        for y, z in product(range(2), repeat=2):
            visible, answer = hidden(y, z)
            other, alternate = hidden(1-y, z)
            self.assertEqual(visible, other)
            self.assertNotEqual(answer, alternate)
            self.assertEqual(hidden(y, z, replace=1-y), (visible, alternate))
