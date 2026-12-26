"""Positive operands on the autonomous 16-command cycle."""

from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_west_eight_logic_hierarchy as gates


class HierarchyTests(unittest.TestCase):
    def test_positive(self):
        for data in product(range(2), repeat=3):
            word = gates.launch(*data)
            self.assertEqual(word ^ gates.BASE, sum(b << i for b, i in zip(data, gates.SITES)))
            self.assertEqual(tuple((word >> i) & 1 for i in gates.SITES), data)
            self.assertLess(word, 1 << 2219)

    def test_control(self):
        _, trace = gates.trace(41918, 5, "python")
        self.assertEqual(trace, [
            (1, 0, 1), (0, 1, 0), (1, 0, 0), (0, 0, 0), (0, 0, 1)])

    def test_full_adder(self):
        for d, e, f in product(range(2), repeat=3):
            _, trace = gates.adder(d, e, f)
            self.assertEqual(trace[212][0], d ^ e ^ f)
            self.assertEqual(trace[244][0], (d & e) | (d & f) | (e & f))


if __name__ == "__main__":
    unittest.main()
