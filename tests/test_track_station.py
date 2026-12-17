from itertools import product
import unittest

from research.track.station import track_station as station
from research.track.needle import track_needle as needle


class StationTests(unittest.TestCase):
    def test_initial(self):
        self.assertEqual(station.prime(1, "python"), {1, 4, 5})
        self.assertEqual(station.prime(2, "python"), {1, 4, 5, 7, 8, 10})
        with self.assertRaises(ValueError):
            station.prime(0)
        with self.assertRaises(ValueError):
            station.Reader((), {1})

    def test_high_first(self):
        v = station.replay("1", ("",), 3, "python")
        self.assertEqual(v.heads, [(1, 1)])
        self.assertEqual(v.halt, 1)
        self.assertEqual(v.available, 4)

    def test_low_waits_locally(self):
        reader = station.Reader(("1",), {1, 4, 5})
        reader.feed([1, 0])
        first = reader.feed([1]*4+[0])
        self.assertEqual(first.head, 0)
        self.assertTrue(reader.sites[4].low)
        self.assertFalse(reader.feed([1, 0]).completed)
        end = reader.feed([1]*7+[0])
        self.assertTrue(end.halt)
        self.assertFalse(reader.sites[4].low)
        self.assertTrue(reader.sites[7].front)

    def test_short_inputs(self):
        for word in ("1", "0", "00", "01", "10", "11"):
            for rules in product(("", "0", "1"), repeat=2):
                r = station.replay(word, rules, 450, "python")
                q = needle.replay(word, rules, 450, "python")
                for k, (second, bit) in enumerate(q.heads):
                    self.assertEqual(r.heads[k], (second-(2 << (3*k)), bit))
                if q.halt is not None:
                    self.assertLessEqual(r.halt, q.halt)

    @unittest.skipUnless(station.EXE.is_file(), "make orbit_fast")
    def test_generated(self):
        for tape in ("01", "11"):
            a = station.replay(tape, ("0", "10"), 33000)
            b = station.replay(tape, ("0", "10"), 33000, "scalar")
            self.assertEqual(a[1:], b[1:])
            if tape == "01":
                self.assertEqual(a.heads[2], (2507, 1))
                self.assertEqual(a.discoveries[0], (2, 17, 75, 83))
                self.assertEqual(a.completions, [3, 2443, 18891, 20427, 32715])
                self.assertEqual((a.halt, a.available), (32715, 32735))
            else:
                self.assertEqual(a.heads[2], (19785, 0))
                self.assertEqual(a.discoveries[0], (2, 17, 73, 81))
                self.assertEqual(a.completions, [257, 19721, 19913])
                self.assertIsNone(a.halt)


if __name__ == "__main__":
    unittest.main()
