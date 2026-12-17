import unittest

from research.compass_queue.overview.compass_queue import body
from research.general.rule30.rule30 import Program, words
from research.track_lyric.west.track_lyric_west import (
    advance, decode, eight, index, lag, log2, pairs, path, replay, slot, span, turn,
)


class West(unittest.TestCase):
    def test_first_even(self):
        for q in range(10000):
            n = 0
            while q >> (3*n) & 1:
                n += 1
            self.assertEqual(index(q), n)
        for n in (15, 200, 3000):
            q = (1 << (3*n))-1
            self.assertEqual(index(q), n)

    def test_direct_slots(self):
        for P in (1, 64, 16384, 1 << 301):
            for q in (0, 1, 2, 3, 7, 8, 63, 64, 65, 400, 1 << 1000):
                width = span(P, q)
                for i in (0, 1, width//2, width-1):
                    for d in range(8):
                        E = slot(P, q, i, d)
                        self.assertEqual(decode(P, E), (q, i, d))
                        self.assertLess(lag(q, d).bit_length(), E)
                        self.assertLess(E, slot(P, q+1, 0, 0))

    def test_path_is_time_only(self):
        P = 64
        E = 1024*P
        self.assertEqual(decode(P, E), (0, 0, 0))
        for i in (0, 15, 30):
            e = E+8*i
            t = P*((1 << e)+7)
            self.assertEqual(log2(t//P), e)
            self.assertEqual(path(P, t), t-3-i)

    def test_raw_yes(self):
        p = Program(("0",))
        P, cycle, _, reads = replay(p, "1", backend="python")
        self.assertEqual((P, cycle, len(reads)), (64, 32768, 206))
        self.assertEqual([(r.q, r.i, c) for r, c in pairs(reads)],
                         [(0, 13, "11"), (1, 26, "10"), (33, 26, "01"), (57, 34, "10")])
        r = reads[-1]
        self.assertEqual((r.E, r.tick, r.site-r.tick, r.raw), (121635093, 15936, -37, 1))
        self.assertIsNone(turn(P, (4,), r.E, r.raw))
        mirror = replay(p, "1", suffix=40)
        self.assertEqual(reads, mirror[-1])

    def test_raw_no(self):
        p = Program(("1",))
        P, cycle, _, reads = replay(p, "1", backend="python")
        self.assertEqual((P, cycle, len(reads)), (64, 16384, 148))
        self.assertEqual([(r.q, c) for r, c in pairs(reads)],
                         [(0, "11"), (1, "10"), (49, "11"), (441, "11")])
        self.assertTrue(all(turn(P, (6,), r.E, r.raw) is not None for r in reads))

    def test_unanchored(self):
        # 1 -> 1 loops. The very same raw path contains an apparent
        # two-command halt with the shifted, otherwise valid startup.
        p = Program(("1",))
        start = 8*(body("00")+1)-(body("1")+1)
        self.assertEqual(start, 289)
        real = replay(p, "00", 3, suffix=70, detached=0)
        fake = replay(p, "1", 3, suffix=70, detached=start)
        self.assertEqual((fake[0], fake[1], len(fake[-1])), (64, 262144, 172))
        a = [(r.q, c) for r, c in pairs(real[-1])]
        b = [(r.q, c) for r, c in pairs(fake[-1])]
        self.assertEqual(a, [(0, "01"), (3, "01"), (27, "10")])
        self.assertEqual(b, [(start+8*q, c) for q, c in a])
        r = fake[-1][-1]
        self.assertEqual((r.E, r.tick, r.site-r.tick, r.raw), (8489271589, 130624, -39, 1))
        self.assertIsNone(turn(64, (6,), r.E, r.raw))

    def test_survey(self):
        for w in words(7):
            q = 0
            for k, b in enumerate(w):
                self.assertEqual(index(q), k)
                q = advance((0,), q, False, int(b))
            self.assertEqual(q+body(w)+1, 8**len(w))
            self.assertEqual(index(q), len(w))

    def test_eight_rule_arithmetic(self):
        for P in ("0", "1", "010"):
            for suffix in words(3):
                trace = list(eight(P, "0"+suffix, 100))
                self.assertTrue(trace)
                self.assertTrue(all(k % 8 == phase for k, phase, _, _ in trace))
                self.assertTrue(all(a[3] < b[3] for a, b in zip(trace, trace[1:])))
        self.assertEqual(list(eight("0", "0", 100))[-1][:3], (40, 0, ""))

    def test_missing_inputs(self):
        for p, w in ((Program(("",)), "1"), (Program(("1",)), "0")):
            with self.assertRaises(ValueError):
                replay(p, w)
        with self.assertRaises(ValueError):
            replay(Program(("1",)), "1", suffix=2)
        with self.assertRaises(ValueError):
            replay(Program(("1",)), "1", suffix=2, detached=-1)
