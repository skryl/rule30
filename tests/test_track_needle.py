from itertools import product
import unittest

from research.track.needle import track_needle as needle
from research.track.singleton.track_singleton import body


class NeedleTests(unittest.TestCase):
    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            needle.prepare("")
        with self.assertRaises(ValueError):
            needle.Reader([])
        self.assertIsNone(needle.edge("0011", 0))

    def test_bits(self):
        for w in ("0", "1", "00", "01", "10", "11", "010", "101"):
            r = 8
            for lead in (5, 6, 7, 8):
                f = needle.Cursor(body(w)//2, lead == r)
                for t in range(lead+1, lead+r*body(w)+1):
                    x = f.position
                    end = f.feed(t & (t-1) == 0)
                    self.assertEqual(abs(f.position-x), 1)
                    self.assertEqual(end, t == lead+r*body(w))

    def test_empty_writes(self):
        a = needle.replay("1", ("",), 6, "python")
        self.assertEqual(a.heads, [(3, 1)])
        self.assertEqual(a.records, [1])
        self.assertEqual(a.halt, 3)
        b = needle.replay("0", ("111",), 6, "python")
        self.assertEqual(b.halt, 3)

    def test_every_short_source(self):
        for tape in ("0", "1", "00", "01", "10", "11"):
            for rules in product(("", "0", "1"), repeat=2):
                r = needle.replay(tape, rules, 450, "python")
                self.assertTrue(r.completions)
                self.assertTrue(r.heads)

    @unittest.skipUnless(needle.EXE.is_file(), "make orbit_fast")
    def test_generated(self):
        rules = ("0", "10")
        for word in ("01", "11"):
            raw = needle.replay(word, rules, 33000)
            scalar = needle.replay(word, rules, 33000, "scalar")
            self.assertEqual(raw[1:], scalar[1:])
            if word == "01":
                self.assertEqual(raw.heads, [(3, 0), (27, 1), (2635, 1), (20427, 0), (32715, 0)])
                self.assertEqual(raw.completions, [3, 2443, 18891, 20427, 32715])
                self.assertEqual(raw.halt, 32715)
            else:
                self.assertEqual(raw.heads, [(3, 1), (281, 1), (19913, 0), (21449, 1)])
                self.assertIsNone(raw.halt)

    def test_moving_crop(self):
        for word in ("01", "11"):
            row = needle.prepare(word, "python")
            a = needle.observe(row, 300, "python", 4)
            b = needle.observe(row, 300, "python", 128)
            self.assertEqual(a, b)
            reader = needle.Reader(("0", "10"))
            other = needle.Reader(("0", "10"))
            for pos in a[1]:
                self.assertEqual(reader.feed(pos), other.feed(9*pos))


if __name__ == "__main__":
    unittest.main()
