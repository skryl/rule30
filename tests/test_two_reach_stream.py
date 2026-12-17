from itertools import product
from unittest import TestCase

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.two_reach.pool.two_reach_pool import catalog
from research.two_reach.stream.two_reach_stream import limit, prefix, replay, schedule, watch

COUNTDOWN = I("decX", 0, 1), I("halt")


class StreamTest(TestCase):
    def test_raw(self):
        for p, s in ((COUNTDOWN, State(0, 1, 0)),
                     (COUNTDOWN, State(0, 5, 0)),
                     ((I("incY", 0),), State(0, 4, 3)),
                     ((I("halt"),), State(0, 100, 100)),
                     ((I("decY", 1, 2), I("incX", 0), I("halt")), State(0, 1, 1))):
            u, stops = schedule(p, s, 4)
            r = replay(u)
            self.assertEqual(r.commands, u)
            self.assertFalse(r.high[0])
            self.assertEqual(r.high, tuple(sorted(r.high)))
            self.assertEqual(r.high, tuple(i == 0 for i in r.packets))
            for k in stops:
                self.assertEqual(r.high[k], p[s.pc].kind == "halt")
                s = s.step(p)

    def test_every_two_label_table(self):
        # Exercise all table choices against one chronological layout.
        for p in product(catalog(2), repeat=2):
            s = State(0, 1, 0)
            u, stops = schedule(p, s, 2)
            self.assertEqual(stops, (2, 19, 30))
            # Evaluate only the literal conjunctions here. The raw test
            # above replays the full, unbroken Rule 30 evolution.
            good, won = True, False
            highs = []
            for q in u:
                good &= bool(q >> 18)
                if q % (1 << 18) == 61660:
                    won |= good
                    good = True
                highs.append(won)
            for k in stops:
                self.assertEqual(highs[k-1], p[s.pc].kind == "halt")
                s = s.step(p)

    def test_extension(self):
        s = State(0, 1, 0)
        w, stops = schedule(COUNTDOWN, s, 6)
        whole = prefix(w)
        for h, k in enumerate(stops):
            self.assertLessEqual(k, limit(2, h))
            u, ends = schedule(COUNTDOWN, s, h)
            self.assertEqual((u, ends), (w[:k], stops[:h+1]))
            self.assertEqual(whole.data[-38*k-8:], prefix(u).data)
        self.assertEqual(prefix(()).start, 0)

    def test_edit(self):
        w, stops = schedule(COUNTDOWN, State(0, 1, 99), 4)
        self.assertEqual(stops, (2, 19, 30, 41, 52))
        normal = replay(w, backend="python")
        self.assertEqual(normal.high.index(True), 24)
        r = replay(w, flip=23)
        self.assertEqual(r.commands, w)
        self.assertFalse(any(r.high))
        self.assertEqual(normal.high, replay(w, flip=24).high)

    def test_no_clock(self):
        for x, hits in ((0, (468, 754, 1040, 1326)), (1, (754, 1040, 1326)), (5, ())):
            w, _ = schedule(COUNTDOWN, State(0, x, 0), 4)
            self.assertEqual(watch(w), hits)
            self.assertEqual(watch(w, backend="python"), hits)
        self.assertEqual(watch(()), ())

    def test_unrestricted_commands(self):
        # A victory followed by every ordered pair of opcodes. False
        # terminals after the victory must give exactly the hits.
        words = (26602, 288746, 61660, 323804)
        w = (323804,)+tuple(a for pair in product(words, repeat=2) for a in pair)
        self.assertEqual(watch(w), tuple(26*i for i, a in enumerate(w) if a == 61660))
        self.assertEqual(watch((26602, 323804)*6), ())

    def test_invalid(self):
        with self.assertRaises(ValueError):
            schedule(COUNTDOWN, State(2, 0, 0), 1)
        with self.assertRaises(ValueError):
            replay((), flip=0)
