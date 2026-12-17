import unittest
from itertools import product

from research.bobbin.tally.bobbin_tally import (accepted, banks, count, initial, labels, patch, program,
                          raw, span, sweep)
from research.bobbin.weft.bobbin_weft import advance


def words(n):
    return ("".join(v) for v in product("01", repeat=n))


class TallyTests(unittest.TestCase):
    def test_uniform_full_adder(self):
        dates = set()
        for v in words(3):
            for r in (4, 7):
                row = count(v, r, initial(v, r))
                m = v[1:].count("1")
                self.assertEqual(row.generated, v[0]+("000", "100", "011")[m])
                self.assertEqual(row.index, v.count("1"))
                if r == 4:
                    dates.add(row.starts)
        self.assertEqual(len(dates), 1)

    def test_double_replacement(self):
        v, r = "110", 5
        origin = initial(v, r)
        for a in words(2):
            row = count(v, r, origin, a)
            self.assertEqual(row.index, 1+a.count("1"))
            for b in words(4):
                other = count(v, r, origin, a, b)
                self.assertEqual(other.generated, row.generated)
                self.assertEqual((other.index, other.relay), (b.count("1"), b))

    def test_higher_arity(self):
        for v in ("0", "1", "00", "11", "0101", "101001", "111111"):
            n = len(v)-1
            self.assertEqual(len(labels(n))+1, span(n))
            r = span(n)
            page = initial(v, r)
            row = count(v, r, page)
            self.assertEqual(row.index, v.count("1"))
            self.assertEqual(count(v, r, page, relay="1"*span(n)).index, span(n))
            self.assertEqual(count(v, r, page, relay="0"*span(n)).index, 0)

    def test_raw_transitions(self):
        t, page = initial("001", 6)
        for sites in banks(2, 6):
            u, q, seen = sweep(t, page, sites)
            self.assertEqual(q, advance(t, page, len(page)))
            self.assertEqual(seen, "".join(page[i] for i in sites))
            t, page = u, q

    def test_preparation(self):
        for v in ("010", "00111", "11"):
            n = len(v)-1
            w = raw(program(v))
            self.assertEqual(len(w), 45*(n+3+span(n))+4)
            self.assertEqual(accepted(w), 60*len(w)+78)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            program("")
        with self.assertRaises(ValueError):
            banks(2, 3)
        with self.assertRaises(ValueError):
            patch("0100", (1, 1), "11")
        with self.assertRaises(ValueError):
            patch("0100", (1, 2), "1")


if __name__ == "__main__":
    unittest.main()
