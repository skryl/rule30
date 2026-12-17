import unittest
from itertools import product

from research.quick_library.lookup import quick_library_lookup as lookup
from research.quick_library.braid.quick_library_braid import PAIRS
from research.quick_library.pace.quick_library_pace import score


class Lookup(unittest.TestCase):
    def test_arbitrary_continuations(self):
        self.assertEqual(lookup.validate(), [(374, 19), (262, 12)])

    def test_one_site_and_opposite_ends(self):
        table = "0011"
        lo, hi = ["00", "01", "01"], ["10", "01", "01"]
        west = lookup.row(0, lo, table)
        east = lookup.row(0, hi, table)
        self.assertEqual((west.start, west.left, west.right), (east.start, east.left, east.right))
        changes = [west.start+i for i, (x, y) in enumerate(zip(west.data, east.data)) if x != y]
        self.assertEqual(changes, [25+116+3*670-79])
        self.assertEqual(lookup.replay(0, lo, table, extra=5)[1:], (6215, "000000"))
        self.assertEqual(lookup.replay(0, hi, table, extra=5)[1:], (5927, "110000"))

    def test_all_one_record_inputs(self):
        for a, pair, b, c in product((0, 1), PAIRS, "01", "01"):
            h = int(pair[a])
            table = b+c
            _, hit, data = lookup.replay(a, [pair], table, extra=2)
            self.assertEqual(hit, 2375-96*h)
            self.assertEqual(data, (table[:h+1][::-1]+"00")[:3])

    def test_table_bits(self):
        pairs = ["10", "01", "11", "00"]
        west = lookup.row(1, pairs, "00000")
        for i in range(5):
            other = lookup.row(1, pairs, "0"*i+"1"+"0"*(4-i))
            self.assertEqual((west.start, west.left), (other.start, other.left))
            changes = [j for j, (x, y) in enumerate(zip(west.data, other.data)) if x != y]
            self.assertEqual(changes, [96*i+85])

    def test_departure_and_empty(self):
        pairs = ["10", "01", "01", "10", "01", "11", "10", "10"]
        table = "011001010"
        for a in range(2):
            h = score(a, pairs)
            _, hit, outputs = lookup.replay(a, pairs, table, extra=12)
            self.assertEqual(hit, 455+1920*len(pairs)-96*h)
            self.assertEqual(outputs, table[:h+1][::-1]+"0"*(12-h))
        self.assertEqual(lookup.replay(0, [], "1", backend="python", extra=2)[1:], (455, "100"))

    def test_invalid(self):
        for args in ((0, [], "00"), (1, ["10"], "1x"), (1, ["2"], "01"), (2, [], "0")):
            with self.assertRaises(ValueError):
                lookup.row(*args)
        with self.assertRaises(ValueError):
            lookup.replay(0, [], "1", extra=-1)


if __name__ == "__main__":
    unittest.main()
