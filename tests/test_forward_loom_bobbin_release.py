from collections import deque
from itertools import product
from unittest import TestCase

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.release.forward_loom_bobbin_release import deadline, replay, seed

PAIRS = ("00", "01", "10", "11")


def changed(bits, m):
    return PAIRS[int(bits, 2) ^ (3 if m % 2 else 0)]


class TestRelease(TestCase):
    def test_all_gates(self):
        for n in range(6):
            dates = set()
            for gate, bits in product(range(16), PAIRS):
                trace = replay(n, gate, bits)
                dates.add(tuple(row[:3] for row in trace.rows))
                self.assertEqual(trace.tick, deadline(n, gate, bits))
                for m, row in enumerate(trace.rows):
                    self.assertEqual(row.bits, changed(bits, m))
                    self.assertEqual((row.tick % 5, row.first % 5, row.second-row.first),
                                     (0, 2, 10))
                self.assertEqual(trace.halted, bool(gate & (1 << int(changed(bits, n), 2))))
                self.assertEqual(trace.halted, trace.period == 0)
            self.assertEqual(len(dates), 1)

    def test_independent_sites(self):
        for n, gate in product((0, 1, 6, 9, 16), range(16)):
            base = seed(n, gate, "00")
            self.assertLessEqual(len(base), 10*(70*(n//2)**3+5)+70)
            first = (len(base)-60)//2+11
            for bits in PAIRS:
                target = seed(n, gate, bits)
                diff = {i for i, (a, b) in enumerate(zip(base, target)) if a != b}
                self.assertEqual(len(target), len(base))
                self.assertEqual(diff, {first+10*j+i for j, bit in enumerate(bits)
                                        if bit == "1" for i in (0, 1)})

    def test_raw_commands(self):
        for n, gate, bits in product((0, 1, 4), range(16), PAIRS):
            trace = replay(n, gate, bits)
            q = deque(seed(n, gate, bits))
            expected = {t: v for row in trace.rows
                        for t, v in zip((row.first, row.second), row.bits)}
            for t in range(trace.tick+trace.period):
                if t in expected:
                    self.assertEqual(q[0], expected[t])
                if t == trace.tick:
                    self.assertEqual("".join(q), trace.queue)
                if q.popleft() == "1":
                    q.extend(TABLE[t % 5])
            self.assertEqual("".join(q), trace.queue)
            self.assertEqual(trace.period % 5, 0)

    def test_every_generated_pair(self):
        for gate, m, bits in product(range(16), range(1, 5), PAIRS):
            trial = replay(4, gate, "01", (m, bits))
            natural = replay(4, gate, changed(bits, m))
            self.assertEqual(trial.rows[m:], natural.rows[m:])
            self.assertEqual(trial[1:], natural[1:])
            self.assertEqual(trial.halted, bool(gate & (1 << int(changed(bits, 4-m), 2))))

    def test_and_changes_branch(self):
        normal = replay(3, 8, "00")
        self.assertEqual(normal[1:], (919, "", 0))
        alternate = replay(3, 8, "00", (2, "10"))
        self.assertEqual(alternate[1:], (1161, "01000", 10))
        self.assertEqual(normal.rows[:2], alternate.rows[:2])
        self.assertEqual(normal.rows[3], (700, 722, 732, "11"))
        self.assertEqual(alternate.rows[3], (700, 722, 732, "01"))

    def test_invalid(self):
        for args in ((-1, 0, "00"), (0, -1, "01"), (0, 16, "00"), (1, 1, "2"),
                     (3, 4, "001"), (2, 7, "00", (3, "01")), (2, 7, "00", (-1, "01")),
                     (2, 7, "00", (1, "0"))):
            with self.assertRaises(ValueError):
                replay(*args)
