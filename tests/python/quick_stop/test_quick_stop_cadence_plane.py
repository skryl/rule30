import unittest
from itertools import product

from research.quick_stop.cadence_plane.quick_stop_cadence_plane import COLUMNS, INPUT, SUPPORT, observe, replay, seed


class PlaneTests(unittest.TestCase):
    def test_fixed_support(self):
        self.assertEqual(INPUT, (81, 24, 89, 32))
        self.assertEqual(COLUMNS, (3, 30, 31, 84))
        self.assertEqual(seed("0000"), SUPPORT)
        for word in map("".join, product("01", repeat=4)):
            for j, site in enumerate(INPUT):
                other = word[:j]+str(1-int(word[j]))+word[j+1:]
                self.assertEqual(seed(word) ^ seed(other), 1 << (site-1))
                self.assertEqual(seed(word) >> (site-1) & 1, int(word[j]))
        for word in ("010", "01X0"):
            with self.assertRaises(ValueError):
                seed(word)

    def test_ordinary(self):
        for w in map("".join, product("01", repeat=4)):
            trace = replay(w)
            self.assertEqual(trace.events, replay(w, "python").events)
            k = w[1::2].count("1")
            self.assertEqual([e.tick for e in trace.events[:4]], [3, 30, 47, 74])
            self.assertEqual([e.pins.head for e in trace.events[:4]], list(map(int, w)))
            self.assertEqual([e.pins.append for e in trace.events[:4]], [0, int(w[1]), 0, int(w[3])])
            self.assertEqual(trace.events[4].tape, "01"*k)
            self.assertEqual(trace.alarm, None if k else 120)
            if k:
                for j, e in enumerate(trace.events[4:]):
                    self.assertEqual(e.tape, ("01"*k)[j % 2:])
                    if j % 2 == 0:
                        self.assertEqual(e.pins.enable, 0)

    def test_single_write_diagnostic(self):
        for a, c in product("01", repeat=2):
            w = a+"0"+c+"0"
            _, original = observe(w, 100)
            _, edited = observe(w, 100, edit=True)
            self.assertEqual(original[:30], edited[:30])
            self.assertEqual(original[30].head, 0)
            self.assertEqual(edited[30].head, 1)
            t = replay(w, edit=True)
            self.assertEqual(t.events, replay(w, "python", edit=True).events)
            self.assertEqual([e.tape for e in t.events[:5]],
                             ["1"+c+"0", c+"001", "001", "01", "1"])
            self.assertIsNone(t.alarm)
        with self.assertRaises(ValueError):
            replay("1111", edit=True)
