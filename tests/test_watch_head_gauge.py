import unittest
from itertools import product

from research.general.orbits.orbits import EXE, sample
from research.watch_head.gauge import watch_head_gauge as gauge


class Gauge(unittest.TestCase):
    def test_all_single_tables(self):
        for f, d, q in product(range(16), range(2), range(2)):
            want = 668 if (f >> (q+2*d)) & 1 else None
            self.assertEqual(gauge.replay([(f, d)], q, limit=750)[1], want)

    def test_timing_and_threshold(self):
        for n, m in product(range(4), repeat=2):
            jobs = gauge.serial(n, m)
            want = 668+1351*n if n <= m else None
            self.assertEqual(gauge.replay(jobs, backend="python")[1], want)
            self.assertEqual(gauge.replay(jobs)[1], want)
        self.assertEqual(gauge.point(4721), -2017)
        self.assertEqual(gauge.replay(gauge.serial(3, 3), limit=4720)[1], None)
        self.assertEqual(gauge.replay(gauge.serial(3, 3), limit=4721)[1], 4721)

    def test_local_countdown(self):
        jobs = gauge.serial(3, 3)
        events = gauge.visits(jobs)
        self.assertEqual(events, gauge.visits(jobs, backend="python"))
        self.assertEqual([p.remaining for p in events], [1, 0, 2, 1, 0, 1, 0, 0])
        self.assertEqual([p.tick for p in events], [668, 683, 2019, 2034, 2049,
                                                    3370, 3385, 4721])
        x = gauge.install(jobs)
        for p in events:
            target = "00" if p.remaining else "11"
            self.assertEqual(gauge.redirect(x, p), target)
            self.assertEqual(gauge.redirect(x, p, "python"), target)

    def test_fixed_time_pair_changes(self):
        # Low/low increments, high/low preserves, high/high decrements.
        jobs = [(12, d) for d in (0, 0, 0, 1, 0, 1, 1, 1, 1)]
        first = {}
        for v in gauge.visits(jobs):
            first.setdefault(v.prefix, v.remaining)
        self.assertEqual(list(first.values()), [1, 2, 2, 1, 0])
        self.assertEqual(gauge.replay(jobs)[1], 6072)
        self.assertIsNone(gauge.replay(jobs[:-1])[1])

    def test_programmed_feedback(self):
        jobs = [(10, 0), (6, 1), (8, 1), (6, 1)]
        self.assertEqual(gauge.replay(jobs)[1], 2019)
        self.assertIsNone(gauge.replay([(10, 0), (6, 1), (8, 0)])[1])
        self.assertEqual(gauge.replay([(6, 1), (6, 1)])[1], 668)

    def test_diagnostic(self):
        for n in (1, 2, 5):
            for m in (n-1, n):
                self.assertIsNone(gauge.reversed_bit(n, m, "python")[1])
        with self.assertRaises(ValueError):
            gauge.reversed_bit(0, 4)

    def test_patch_factorization(self):
        for i, j in product(range(3), repeat=2):
            x = gauge.install(gauge.serial(15*i, 15*j))
            a = gauge.install(gauge.serial(15*i, 0))
            b = gauge.install(gauge.serial(0, 15*j))
            self.assertEqual(len(x.data), 14430*(i+j)+4958)
            self.assertEqual(x.data, b.data[:-5]+a.data[-5-14430*i:])
            self.assertEqual((x.left, x.right), (a.left, b.right))

    def test_no_input(self):
        for q in (0, 1):
            self.assertEqual(gauge.visits([], q), [])
            self.assertIsNone(gauge.replay([], q)[1])
        with self.assertRaises(ValueError):
            gauge.serial(-1, 3)
        with self.assertRaises(ValueError):
            gauge.replay([], limit=-1)

    @unittest.skipUnless(EXE.is_file(), "long native replay")
    def test_long_orbit(self):
        self.assertEqual(gauge.replay(gauge.serial(45, 45))[1], 61463)
        self.assertIsNone(gauge.replay(gauge.serial(45, 44))[1])
        self.assertIsNone(gauge.reversed_bit(45, 45)[1])
        jobs = gauge.serial(45, 45)
        events = gauge.visits(jobs)
        p = max(events, key=lambda v: v.remaining)
        self.assertEqual(p.remaining, 23)
        self.assertEqual(gauge.redirect(gauge.install(jobs), p), "00")
        _, marker = sample(gauge.install(jobs), [(61463, gauge.point(61463), 9)])
        self.assertEqual(marker, [gauge.WORD])


if __name__ == "__main__":
    unittest.main()
