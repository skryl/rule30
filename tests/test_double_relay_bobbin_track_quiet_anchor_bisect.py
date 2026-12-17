import unittest

from research.double_relay_bobbin_track.quiet.double_relay_bobbin_track_quiet import number
from research.double_relay_bobbin_track.quiet_anchor_bisect.double_relay_bobbin_track_quiet_anchor_bisect import (
    Gate, TWO, branch, choose, physical, reduced, room
)


class BisectTest(unittest.TestCase):
    def test_all_clock_colors(self):
        for p in (4, 8):
            for code in range(1 << p):
                def color(i, v):
                    tail = int(v[2:], 2)
                    j = i+int(v[0])+2*int(v[1])+tail*tail+tail*code
                    return ((code >> (j % p)) ^ (j//p)) & 1
                plan = choose(4, p, 2, color)
                self.assertLessEqual(plan.phase, 2*p)
                self.assertLessEqual(len(plan.probes), plan.limit)
                self.assertTrue(plan.labels)
                for w in plan.labels:
                    for a, b in TWO:
                        self.assertEqual(color(plan.phase, plan.gate.vector(w, a, b)),
                                         bool(plan.gate.weight(a, b)))

    def test_long_search(self):
        p, d = 1 << 329, 1 << 56

        def affine_start(i, v):
            return ((i+int(v[0])+d*number(v[1:]))//p) & 1

        plan = choose(5, p, d, affine_start)
        self.assertEqual((plan.phase, plan.gate, plan.labels),
                         (2*p-15*d-1, Gate(0, 0, 1, 1), ("111",)))
        self.assertEqual((len(plan.probes), plan.limit), (332, 606))
        queried = set(plan.probes)
        replica = choose(5, p, d, lambda i, v: affine_start(i, v) ^ (i not in queried))
        self.assertEqual(plan, replica)

    def test_labels(self):
        for r in range(1024):
            n = room(r)
            self.assertGreaterEqual(1 << (n+1), (32*(n+1)**2) << r)
        plan = next(reduced())[0]
        self.assertEqual(plan.labels, ("01010", "11011", "11110"))
        self.assertEqual(plan.probes, (0,))
        inputs = set()
        for w in plan.labels:
            for x, y in TWO:
                q = branch(plan.gate, w, x, y)
                self.assertEqual(q.k, 896)
                self.assertEqual(q.appendant, 32*bool(x or y))
                self.assertEqual(q.generated, "101101"*(x+y))
                inputs.add(q.initial)
        self.assertEqual(len(inputs), 12)

    def test_physical(self):
        records = list(physical(3, 6, 22))
        self.assertEqual(len(records), 4)
        for plan, w, x, y, record in records:
            self.assertEqual((plan.phase, plan.gate, w), (2, Gate(0, 0, 0, 1), "1"))
            self.assertEqual(plan.probes, (0, 16, 8, 12, 4, 2, 1))
            yes = (x, y) == (0, 1)
            self.assertEqual(record.report, (197, 6767, yes))
            self.assertEqual(record.capture, (261, 6831, not yes))
            self.assertEqual((record.first, record.forced),
                             (17353, None) if yes else (None, 17353))

    def test_errors(self):
        for m, p, d in ((1, 8, 2), (2, 3, 1), (3, 2, 2), (2, 16, 3)):
            with self.assertRaises(ValueError):
                choose(m, p, d, lambda i, v: 0)
        with self.assertRaises(ValueError):
            choose(3, 8, 2, lambda i, v: 1)
        with self.assertRaises(ValueError):
            choose(3, 8, 2, lambda i, v: 2)
        with self.assertRaises(ValueError):
            next(reduced(3, 2))
        with self.assertRaises(ValueError):
            room(-1)


if __name__ == "__main__":
    unittest.main()
