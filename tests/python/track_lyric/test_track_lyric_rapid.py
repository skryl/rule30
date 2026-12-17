import unittest

from research.compass_queue.overview.compass_queue import body
from research.general.rule30.rule30 import Program, words
from research.track_lyric.rapid.track_lyric_rapid import Mark, date, decode, decisions, listen, path, pitch, replay
from research.track_lyric.west.track_lyric_west import span


class Rapid(unittest.TestCase):
    def test_calendar(self):
        for P in (1, 64, 16384, 1 << 128):
            for q in (*range(150), *(1 << j for j in (33, 99, 300))):
                stop = span(P, q)
                self.assertEqual(stop, P*pitch(q))
                previous = -1
                for i in (0, 1, stop//2, stop-1):
                    for d in range(8):
                        t = date(P, q, i, d)
                        self.assertGreater(t, previous)
                        self.assertGreaterEqual(t, (q+1)**3)
                        self.assertLess(t, 262144*P**2*(q+1)**3)
                        self.assertEqual(decode(P, t), (q, i, d))
                        self.assertEqual(path(P, t), t-3-i)
                        previous = t
                self.assertLess(previous, date(P, q+1, 0, 0))

    def test_positive(self):
        P, periods, reads = replay(Program(("0",)), "1")
        self.assertEqual((P, max(periods.values()), len(reads)), (64, 32768, 206))
        self.assertEqual([(r.before.q, c) for r, c in decisions(reads)],
                         [(0, "11"), (1, "10"), (33, "01"), (57, "10")])
        self.assertEqual(sum(r.report for r in reads), 1)
        self.assertEqual((reads[-1].tick, reads[-1].ray), (31885909835328, -37))
        self.assertEqual(reads[-1].after, Mark())
        for r in reads:
            self.assertEqual(path(P, r.tick), r.tick+r.ray)
            self.assertEqual((r.tick-r.reduced) % periods[r.ray], 0)
            for u in (r.tick-1, r.tick+1):
                for bit in (0, 1):
                    self.assertEqual(listen(P, (4,), r.before, u, bit), (r.before, False))

    def test_live(self):
        P, periods, reads = replay(Program(("1",)), "1")
        self.assertEqual((P, max(periods.values()), len(reads)), (64, 16384, 148))
        self.assertEqual([(r.before.q, c) for r, c in decisions(reads)],
                         [(0, "11"), (1, "10"), (49, "11"), (441, "11")])
        self.assertFalse(any(r.report for r in reads))

    def test_common_cut(self):
        P = 64
        for n in range(8):
            cut = date(P, 8**n, 0, 0)
            pending = set()
            for w in words(n):
                if len(w) != n:
                    continue
                u = "1"+w
                previous = 8**n-body(u[:-1])-1
                last = 8**(n+1)-body(u)-1
                self.assertLess(date(P, previous, span(P, previous)-1, 7), cut)
                self.assertLessEqual(cut, date(P, last, 0, 0))
                pending.add(date(P, last, 0, 0))
            self.assertEqual(len(pending), 2**n)

    def test_invalid(self):
        for w in ("", "0", "01"):
            with self.assertRaises(ValueError):
                replay(Program(("0",)), w)
        with self.assertRaises(ValueError):
            replay(Program(("0",)), "1", limit=1000)
        with self.assertRaises(ValueError):
            replay(Program(("0",)), "1", suffix=4)
