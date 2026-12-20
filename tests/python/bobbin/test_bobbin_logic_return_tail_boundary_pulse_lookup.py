from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_boundary_pulse_lookup as lookup


class LookupTest(TestCase):
    def test_all_tables_and_addresses(self):
        seen = set()
        for mask in range(256):
            values = tuple(bool((mask >> j) & 1) for j in range(8))
            data = lookup.load(mask)
            self.assertEqual(data, lookup.load(values))
            self.assertEqual(len(data), lookup.WIDTH)
            word = int(data[::-1], 2)
            ones, zeros = lookup.evidence(data, lookup.Q, 12)
            self.assertEqual(ones, word)
            self.assertEqual(zeros ^ ones, (1 << lookup.WIDTH)-1)
            self.assertEqual(tuple(lookup.read(data, i) for i in range(8)), values)
            seen.add(data)
        self.assertEqual(len(seen), 256)

    def test_unknown_boundary(self):
        # All certainty at the left edge is deliberately dropped after tick zero.
        self.assertEqual(lookup.evidence("000000", "", 3), (0, 0))
        self.assertEqual(lookup.evidence("000000", "0"*3, 3), (0, 63))

    def test_validation(self):
        for f in (-1, 256, (0, 1), (0, 1, 2, 3, 4, 5, 6, 7)):
            with self.assertRaises(ValueError):
                lookup.load(f)
        with self.assertRaises(ValueError):
            lookup.read(lookup.load(0), 8)

    def test_four_bit_parity(self):
        data = lookup.wide(57783200)
        self.assertEqual(len(data), 2084)
        for i in range(16):
            self.assertEqual(lookup.read(data, i), i.bit_count() % 2)
