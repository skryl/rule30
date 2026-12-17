"""Direct full-cone checks for the repeating live branch."""

import unittest
from itertools import product

from research.double_tape.probe.double_tape_probe import detector, install, observe, tape


class Probe(unittest.TestCase):
    def test_two_independent_cells(self):
        base = install(4)
        for p, u in product(range(2), repeat=2):
            x = install(4, p, u)
            changed = {i for i in range(base.start, 230) if base[i] != x[i]}
            self.assertEqual(changed, ({10} if p else set()) | ({211} if u else set()))
            out = observe(x, 4)
            self.assertEqual(out.samples, (p, (1-p)*(1-u), (1-p)*u, p*u))
            self.assertEqual(out.states, (1,) + tuple(1+b for b in out.samples))
            self.assertEqual(out.alarms, tuple((404*i, s) for i, s in enumerate(out.states)))

    def test_untouched_recurrence(self):
        for n, p, expected in [(19, 0, "11211121211211111121"), (12, 1, "1211121121111")]:
            out = observe(install(n, p), n)
            self.assertEqual("".join(map(str, out.states)), expected)
            self.assertTrue(all(a*b == 0 for a, b in zip(out.samples, out.samples[1:])))
            self.assertTrue(any(out.samples[5:]))

    def test_intervention(self):
        row = install(10, right="1001", extra="0010010")
        for i in (0, 1, 3):
            for b in (0, 1):
                out = observe(row, 10, edits=[(i, b)])
                self.assertEqual(out.samples[i], b)
                self.assertEqual(out.states[i+1], b+1)

    def test_exterior_and_tape(self):
        self.assertEqual(tape(2), tape(2, "python"))
        self.assertEqual(tape(4)[-len(tape(3)):], tape(3))
        self.assertEqual(len(detector(1)), 414)
        for p in (0, 1):
            for tail in ("101", "11100", "0111011"):
                x = install(5, p, right=tail, left="10101", extra=tail)
                self.assertEqual(observe(x, 5).samples[0], p)

    def test_reject_bad_edits(self):
        with self.assertRaises(ValueError):
            observe(install(2, 1), 2, edits=[(1, 0)])
        with self.assertRaises(ValueError):
            observe(install(1), 1, edits=[(1, 0)])
        with self.assertRaises(ValueError):
            install(2, 2)
        with self.assertRaises(ValueError):
            detector(0)
        with self.assertRaises(ValueError):
            tape(-1)
