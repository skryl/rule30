from itertools import product
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_boundary_pulse_search as search
from research.general.orbits.orbits import EXE


class SearchTest(TestCase):
    def test_two_literal_regions(self):
        self.assertEqual(len(search.SUFFIX), 928)
        for a, b in product("01", repeat=2):
            record = search.record(int(a), int(b))[::-1]
            self.assertEqual(len(record), search.WIDTH)
            self.assertEqual(record[:21], search.A[int(a)])
            self.assertEqual(record[21:48], search.B[int(b)])
            self.assertEqual(record[48:], search.SUFFIX)

    def test_common_rows(self):
        for m in range(16):
            a, b = ("01"*m)[:m], ("101"*m)[:m]
            x, y = search.finite(a, b), search.stream(a, b, "01", "10")
            self.assertEqual((x.start, x.left), (y.start, y.left))
            self.assertEqual(x.data[:m*search.WIDTH], y.data)
            self.assertEqual((x.start+len(x.data)-1) % 20, 0)
            self.assertEqual((len(x.left), len(x.right), len(y.right)), (632, 20, 1952))

    def test_validation(self):
        for a, b in (("01", "0"), ("2", "1")):
            with self.assertRaises(ValueError):
                search.finite(a, b)
        with self.assertRaises(ValueError):
            search.stream("", "", "", "")

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_all_pairs(self):
        for a, b in product("01", repeat=2):
            for prepare in (search.finite, search.stream):
                r = search.scan(prepare(a, b), 0)
                self.assertEqual(r.matches, (2088,) if a == b == "1" else ())
                self.assertEqual(r.clock, "0" if a == b == "1" else "1")

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_first_match(self):
        for a, b, first in (("1011", "0111", 2), ("010001", "101011", 5),
                            ("011"*4+"1", "100"*4+"1", 12)):
            for prepare in (search.finite, search.stream):
                r = search.scan(prepare(a, b), first)
                self.assertEqual(r.matches, (2088+1896*first,))
                self.assertEqual(r.clock, "1"*first+"0")

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_infinite_extension(self):
        quiet = search.stream("001", "110", "101", "010")
        r = search.scan(quiet, 12)
        self.assertEqual(r.clock, "1"*13)
        self.assertEqual(r.matches, ())
        late = search.stream("001", "110", "101", "011")
        r = search.scan(late, 5)
        self.assertEqual(r.matches, (11568,))
        self.assertEqual(r.clock, "111110")
