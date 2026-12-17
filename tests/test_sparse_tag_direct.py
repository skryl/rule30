from itertools import product
from unittest import TestCase, skipUnless

from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, PIN
from research.general.rule30.rule30 import words
from research.general.sparse_tag.sparse_tag import source
from research.general.sparse_tag.sparse_tag_direct import copied, encode, replay, tape


class SparseDirect(TestCase):
    def test_source(self):
        for x, y in product(words(4), repeat=2):
            raw = tape(x, y)
            self.assertEqual(raw[7::14], x + "0" + y + "0")
            self.assertEqual(raw[3::14], "0" * (len(x) + len(y) + 2))
            mark = source(raw).mark
            self.assertEqual(mark is not None, x.count("1") != y.count("1"))
            self.assertTrue(mark is None or mark >= len(raw))

    @skipUnless(PIN.is_file(), "build hidden_tile_pin for direct comparisons")
    def test_layout(self):
        x, y = "101", "10"
        a = encode(x, y)
        b = encode(x, "00")
        self.assertEqual(a.start, b.start)
        self.assertEqual(copied(x, y), "10101")
        j = 90 + 1140 * 5 - 8280 * 4 - a.start
        self.assertEqual(a.data[j:j + 8280], BLOCKS[0])
        self.assertEqual(a.data[:j] + BLOCKS[1] + a.data[j + 8280:], b.data)

    @skipUnless(PIN.is_file(), "build hidden_tile_pin for direct comparisons")
    def test_reports(self):
        for x, y in (("", ""), ("0", "0"), ("1", "0"), ("0", "1"), ("01", "10"), ("101", "00")):
            a, b, n = x.count("1"), y.count("1"), len(x) + len(y)
            first = None
            if a < b:
                first = 1224 + 7140 * n + 1326 * (a + len(y) - b)
            if b < a:
                first = 1274 + 7140 * n + 1326 * len(y)
            trace, _, result = replay(x, y)
            self.assertEqual(result.first, first)
            self.assertEqual(first is None, trace.mark is None)

    def test_errors(self):
        for bad in ("a", None, "10x"):
            with self.assertRaises(ValueError):
                tape(bad, "01")
            with self.assertRaises(ValueError):
                encode("0", bad)
