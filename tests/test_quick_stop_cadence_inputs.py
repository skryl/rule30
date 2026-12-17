import unittest
from itertools import product

from research.quick_stop.cadence_inputs.quick_stop_cadence_inputs import SUPPORT, TRIALS, observe, replay, seed


class IndependentInputTests(unittest.TestCase):
    def test_layout(self):
        for a, b, c, d in product("01", repeat=4):
            z = seed(a+b+c+d)
            self.assertLess(z, 1 << 56)
            self.assertEqual([z >> (k-1) & 1 for k in (40, 35, 32, 43)], list(map(int, a+b+c+d)))
            self.assertEqual(z >> 27 & 1, 1-int(a))
            self.assertEqual(z & ~((1 << 34) | (1 << 42)), SUPPORT[a+c])
            self.assertEqual(z ^ seed(a+str(1-int(b))+c+d), 1 << 34)
            self.assertEqual(z ^ seed(a+b+c+str(1-int(d))), 1 << 42)
        with self.assertRaises(ValueError):
            seed("000")

    def test_unedited(self):
        for w in map("".join, product("01", repeat=4)):
            k = w[1::2].count("1")
            for backend in ("auto", "python"):
                r = replay(w, backend)
                self.assertEqual([e.bit for e in r.events[:4]], list(map(int, w)))
                self.assertEqual([e.tick for e in r.events[:4]], [3, 30, 47, 74])
                self.assertEqual(r.events[4].tape, "01"*k)
                self.assertEqual(r.report, None if k else 120)
                if k:
                    self.assertEqual(r.events[5].tape, ("01"*k)[1:])
                    self.assertEqual(r.events[6].tape, "01"*k)

    def test_single_contact_edits(self):
        for w in TRIALS:
            for backend in ("auto", "python"):
                _, a = observe(w, 74, backend)
                _, b = observe(w, 74, backend, edit=True)
                self.assertEqual(a[:30], b[:30])
                self.assertEqual(a[30].odd, 1-b[30].odd)
                self.assertEqual(a[30].even, b[30].even)
                orig = replay(w, backend)
                changed = replay(w, backend, edit=True)
                target = w[:1]+str(1-int(w[1]))+w[2:]
                self.assertEqual(changed.events, replay(target, backend).events[1:])
                self.assertEqual(changed.events[0].tape[1:], orig.events[1].tape[1:])
                self.assertIsNone(changed.report)
        with self.assertRaises(ValueError):
            replay("0010", edit=True)
