"""Single-site interventions and all-tick scans on stationary receivers."""
from itertools import product
import unittest

from research.double_tape.station.double_tape_station import (
    ALARM, CYCLE, STEP, TEST, Gate, clock, depth, guarded, joint, observe, seed, tap,
)
from research.general.orbits.orbits import cone, sample


class Station(unittest.TestCase):
    def test_nand_and_one_site(self):
        script = (1, 0, 1, 1, 1, 0)
        x, y = (seed(script, q, tail="010010", backend="python") for q in (0, 1))
        self.assertEqual([i+x.row.start for i, (a, b) in
                          enumerate(zip(x.row.data, y.row.data)) if a != b], [-2])
        ctrl = seed((0, *script[1:]), 1, tail="010010", backend="python")
        self.assertEqual([i+y.row.start for i, (a, b) in
                          enumerate(zip(y.row.data, ctrl.row.data)) if a != b], [-22])
        for q, source in enumerate((x, y)):
            for edit in (False, True):
                result = observe(source, flip=(0, -22) if edit else None)
                expected, hits = [], []
                bit = q
                for i, p in enumerate(script):
                    expected.append(Gate(i*STEP, p, 0, bit))
                    if p and not bit:
                        hits.append(i*STEP)
                    bit = 1-bit*(p ^ (i == 0 and edit))
                self.assertEqual(result.gates, tuple(expected))
                self.assertEqual(result.hits, tuple(hits))

    def test_clock(self):
        self.assertEqual(len(ALARM), 308)
        for q in (0, 1):
            a = clock(12, q, tail="100110"*80)
            result = observe(a)
            self.assertEqual(result.hits, () if q else tuple(range(0, a.last+1, CYCLE)))
            self.assertEqual(result.gates, tuple(Gate(i*STEP, 1, i % 2, q ^ (i % 2))
                                                 for i in range(12)))
            # Cross-check a different implementation of the raw orbit.
            ticks = [0, 101, 302, 303, 606, 607, 1212, a.last]
            _, words = sample(a.row, [(t, -308, 308) for t in ticks], "python")
            self.assertEqual([w == ALARM for w in words], [t in result.hits for t in ticks])

    def test_guard_and_two_independent_controls(self):
        for p, q in product(range(2), repeat=2):
            a = guarded(5, q, p, tail="111011"*60)
            hits = tuple(a.date+CYCLE*i for i in range(3))
            r = observe(a)
            self.assertEqual(r.guard, (q, 1))
            self.assertEqual(r.header, (p, q))
            self.assertEqual(r.hits, hits if p != q else ())
            for edit in ((0, 664), (664, -7)):
                self.assertEqual(observe(a, flip=edit).hits, () if p != q else hits)

    def test_joint_and_geometric_intervention(self):
        self.assertEqual(depth(5930), 9650)
        # The 83-stage version tests through the prehistory as well.
        for k, a in ((0, 0), (4, 0), (4, 256)):
            rows = []
            for n in (0, 10**20):
                x = joint(a, n, 5, k=k, short=True)
                rows.append(x.row)
                self.assertEqual(x.date, 5930+8*k+967)
                self.assertEqual(x.wire, 679+8*k)
                for edit in (False, True):
                    r = observe(x, flip=(TEST, x.wire) if edit else None)
                    self.assertEqual(r.wire, int(n == 0))
                    flag = int(a == 0 and ((n == 0) ^ edit))
                    self.assertEqual(r.guard, (flag, 1))
                    self.assertEqual(r.header, (0, flag))
                    self.assertEqual(r.hits, tuple(x.date+CYCLE*i for i in range(3))
                                     if flag else ())
            left, right = rows
            upper = max(left.start+len(left.data), right.start+len(right.data))
            self.assertEqual(left.start, right.start)
            self.assertEqual(sum(a != b for a, b in zip(cone(left, left.start, upper),
                                                         cone(right, right.start, upper))), 1)

    def test_unmodified_compass(self):
        for n in (0, 1):
            cases = []
            for c in (9*n, 9*n+1, 10**20):
                x = tap(c, n, 5, short=True, tail="11011"*10)
                cases.append(x)
                r = observe(x)
                self.assertEqual(r.guard, (int(c == 9*n), 1))
                self.assertEqual(r.hits, tuple(x.date+CYCLE*i for i in range(3))
                                 if c == 9*n else ())
            z = 1+8*x.depth-x.contact
            self.assertEqual(len({cone(case.row, case.row.start, z) for case in cases}), 1)

    def test_validation(self):
        with self.assertRaises(ValueError):
            seed([], 1)
        with self.assertRaises(ValueError):
            clock(1, -1)
        with self.assertRaises(ValueError):
            joint(16, 0, 1, k=1)


if __name__ == "__main__":
    unittest.main()
