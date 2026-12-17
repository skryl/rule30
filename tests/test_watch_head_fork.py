import unittest
from itertools import product

from research.general.orbits.orbits import EXE, cone, sample
from research.watch_head.chip import watch_head_chip as chip
from research.watch_head.fork import watch_head_fork as fork


class Fork(unittest.TestCase):
    def test_inverse(self):
        # Independent scalar inversion by descending rays for arbitrary sizes.
        for n in range(1, 34):
            past = ("0010110"*5)[:n]
            target = past
            drive = fork.rail(n)
            for i in range(n):
                x = target+f"{int(drive[i % 15]):02b}"[::-1]
                target = "".join(str(int(a) ^ (int(b) | int(c)))
                                 for a, b, c in zip(x, x[1:], x[2:]))
            self.assertEqual(fork.undo(n, target, drive, "python"), past)
            if n in (1, 7, 13, 18, 22, 33):
                self.assertEqual(fork.undo(n, target, drive, "auto"), past)

    def test_exteriors_and_control_bit(self):
        stages = [fork.amplify(0, 8, 1)]
        x = fork.install(stages, backend="python")
        y = fork.install(stages, 1)
        self.assertEqual((x.left, x.right), (chip.LEFT, "0"))
        self.assertEqual((x.start, x.data[:-2]), (y.start, y.data[:-2]))
        self.assertEqual((x.data[-2:], y.data[-2:]), ("01", "11"))
        # Check three full periods outside the final deck.
        want = chip.LEFT[::-1]*3
        for row, bit in [(x, 0), (y, 1)]:
            got = sample(row, [(669, 669-966-len(want), len(want)+5)])[1][0]
            self.assertEqual(got, want+f"010{bit}1")

    def test_nominal_clock(self):
        for r in range(5):
            results = []
            for k in range(r+1):
                _, (e,), q = fork.replay([fork.compare_at(r, k)], backend="python")
                self.assertEqual((e.last, e.amount, q), (1, k, int(k == 0)))
                self.assertEqual(e.site, -294-573*r)
                self.assertEqual(e.release, 669+1351*r+15*k)
                results.append(e.test)
            self.assertEqual(set(results), {668+1351*r})

    def test_lower_independent(self):
        stages = [fork.amplify(1, 8, 1)]
        cut = -962*5
        x = fork.install([fork.compare_at(2, 0)]+stages)
        for p in (fork.compare_at(2, 2), fork.amplify(2, 13, 1), [(0, 0)]*5):
            y = fork.install([p]+stages)
            self.assertEqual(x.start, y.start)
            self.assertEqual(cone(x, x.start, cut), cone(y, y.start, cut))

    def test_all_tables(self):
        for f, q, d in product(range(16), range(2), range(2)):
            _, (e,), out = fork.replay([fork.amplify(1, f, d)], q)
            v = (f >> (q+2*d)) & 1
            self.assertEqual((e.source, e.last, e.amount, out), (q, 0, 2-2*v, v))

    def test_cascade(self):
        jobs = [(6, 1), (8, 1), (6, 1), (14, 1)]
        stages = [fork.amplify(1, f, d) for f, d in jobs]
        _, events, out = fork.replay(stages, final=[(6, 1)])
        self.assertEqual(out, 0)
        self.assertEqual([e.source for e in events], [0, 1, 1, 0])
        self.assertEqual([e.amount for e in events], [0, 0, 2, 0])
        self.assertEqual([e.last for e in events], [0]*4)
        self.assertEqual([e.test+1 for e in events], [2020, 4040, 6060, 8080])

    def test_diversion(self):
        for k, d in product(range(2), range(2)):
            s = [fork.compare_at(1, k), fork.amplify(2, 8, d)]
            for toggle in (None, 0):
                _, (first, second), out = fork.replay(s, toggle=toggle)
                q = (1-k) ^ int(toggle == 0)
                self.assertEqual((first.flag, second.source, second.last), (1-k, q, 0))
                self.assertEqual((second.amount, out), (3*(1-(q & d)), q & d))

    def test_no_stages(self):
        for q in range(2):
            self.assertEqual(fork.install([], q), chip.install([], q))
            self.assertEqual(fork.replay([], q)[1:], ([], q))
            self.assertEqual(fork.replay([], q, [(6, 1)])[1:], ([], 1-q))

    def test_input_checks(self):
        with self.assertRaises(ValueError):
            fork.compare_at(1, 2)
        with self.assertRaises(ValueError):
            fork.install([[(6, 1)]*2])
        with self.assertRaises(ValueError):
            fork.replay([[(15, 1)]*3])
        with self.assertRaises(ValueError):
            fork.replay([], toggle=0)

    @unittest.skipUnless(EXE.is_file() and fork.PRELOAD.is_file(), "long native replay")
    def test_concurrent_readout(self):
        _, (a, b), out = fork.replay([fork.compare_at(46, 46), fork.amplify(0, 8, 1)])
        self.assertEqual((a.amount, b.amount, out), (46, 1, 0))
        self.assertLess(b.release+5, a.release)
