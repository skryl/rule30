import unittest
from itertools import product

from research.penta.trigger.penta_trigger import direct, jobs, pack


class TriggerTests(unittest.TestCase):
    def test_one_bit_and_dates(self):
        for k in range(5):
            u, v = "43210", "123"
            x = pack(u, v, k, 0)
            y = pack(u, v, k, 1)
            self.assertEqual([i for i, (a, b) in enumerate(zip(x, y, strict=True)) if a != b], [0])
            low = direct("21", u, v, k, 0)[0]
            high = direct("21", u, v, k, 1)[0]
            self.assertEqual([t-s for (s, _), (t, _) in zip(low, high, strict=True)],
                             [0] + [5*j for j in range(k+1)])
            for trace in (low, high):
                self.assertEqual([t % 5 for t, _ in trace], [0]*(k+1) + [1])
                self.assertTrue(all(b[0] > a[0] for a, b in zip(trace, trace[1:])))

    def test_binary_sweeps(self):
        for u, v in product(("", "0", "1", "2", "3", "4", "01234"), repeat=2):
            for q in (0, 1):
                events, phase, digits = direct("432", u, v, 1, q)
                self.assertEqual((phase, digits), (0, (u, v)[q]))
                self.assertEqual([b for _, b in events], [q]*3)

    def test_generated_bit(self):
        for q in (0, 1):
            for edit in range(1, 6):
                events, phase, digits = direct("", "30", "401", 4, q, edit)
                self.assertEqual([b for _, b in events], [q]*edit + [1-q]*(6-edit))
                self.assertEqual((phase, digits), (0, ("401", "30")[q]))

    def test_counter_jobs(self):
        for q in (0, 1):
            for edit in (None, 2):
                size, events, highs = jobs(2, q, edit)
                self.assertEqual(size, 633713826550335)
                expected = [q, q] + [1-q if edit else q]*2
                self.assertEqual([b for _, b in events], expected)
                self.assertEqual(highs, 197502091720 * expected[-1])

    def test_reject(self):
        for u, k, q in (("6", 0, 0), ("1", -1, 1), ("", 0, 2)):
            with self.assertRaises(ValueError):
                pack(u, "", k, q)
        with self.assertRaises(ValueError):
            direct("", "", "", 2, 0, 0)
