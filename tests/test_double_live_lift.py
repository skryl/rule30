from unittest import TestCase

from research.double.live_ladder.double_live_ladder import step
from research.double.live_lift.double_live_lift import Lift, State, STROBE, install, replay, stride


class LiftTest(TestCase):
    def assert_stored(self, q, tick, n, marker):
        self.assertEqual([q.tap(j).at(tick) for j in range(n+2)], [1]*n+[0, marker])
        self.assertEqual(q.tap(0).at(tick), int(n > 0))

    def test_direct_unary_increment_and_decrement(self):
        for i, j in ((1, 0), (0, 1), (3, 4)):
            row = install(i, j)
            q = Lift(row)
            _, t = q.arm(64*(2*i+j+2)+59, i+j)
            self.assert_stored(q, t, i+j, 1)
            for n in range(i+j, 13):
                u = q.increment(t, n, n%2)
                self.assertIn(u-t, [STROBE*k*(1 << n) for k in (1, 3, 5, 7)])
                self.assert_stored(q, u, n+1, n%2)
                t = u
            for n in range(13, 0, -1):
                u = q.decrement(t, n, n%2)
                self.assertIn(u-t, [STROBE*k*(1 << (n-1)) for k in (1, 3)])
                self.assert_stored(q, u, n-1, n%2)
                t = u
            with self.assertRaises(ValueError):
                q.decrement(t, 0, 1)

    def test_three_growing_rounds(self):
        for x, y in ((1, 0), (0, 1), (2, 1), (1, 2), (0, 3), (3, 0)):
            count = 3 if x+y == 1 else 1
            row = install(x, y)
            early, visits = replay(row, count, "python")
            q = Lift(row)
            s = early[-1].state
            last = early[-1].tick
            self.assertLessEqual(visits[0].tick-last, STROBE*stride(x+y))
            turns, returns = [], []
            for v in visits:
                self.assertGreater(v.tick, last)
                self.assertEqual((v.tick-last) % STROBE, 0)
                self.assertEqual(v.state, s)
                self.assert_stored(q, v.tick, v.mass, v.mode)
                if v.mode:
                    self.assertIn(s.pc, ("boost", "grow"))
                    self.assertEqual(s.x, v.mass)
                    self.assertEqual(s.y, 0)
                else:
                    self.assertEqual(v.mass, s.x+s.y+s.pc.startswith("add"))
                    self.assertEqual(v.flag, s.pc in ("drain", "back1") and
                                     (s.x if v.direction else s.y) == 0)
                    if v.flag:
                        (turns if v.direction else returns).append(v.mass)
                    self.assert_stored(q, v.tick+STROBE*stride(v.mass), v.mass, 0)
                s, last = step(s), v.tick
            totals = [x+y+2*(k+1) for k in range(count)]
            self.assertEqual((turns, returns), (totals, totals))
            self.assertEqual(visits[-1].state, State("boost", totals[-1], 0))
        self.assertFalse(replay(install(1, 1), 2)[1])

    def test_same_time_opposite_leg_after_one_flip(self):
        row = install(1, 0)
        q = Lift(row)
        _, visits = replay(row, 3)
        turns = [v for v in visits if v.direction and v.flag]
        self.assertEqual([(v.tick, v.tap) for v in turns],
                         [(1077565, 10), (227752045, 18), (2259477165, 21)])
        for v in turns:
            branch = q.fork(v)
            n = v.mass
            self.assertEqual(len(branch), 2*n+1)
            expected = State("drain", n, 0)
            start = visits.index(v)+1
            original = visits[start:start+2*n+1]
            self.assertEqual(original[0].state, State("back0", 0, n))
            self.assertEqual(original[-1].state, State("back1", n, 0))
            for a, b in zip(original, branch):
                self.assertEqual((a.tick, a.tap, a.mass, a.mode, a.flag),
                                 (b.tick, b.tap, b.mass, b.mode, b.flag))
                self.assertEqual((a.direction, b.direction), (0, 1))
                self.assertEqual(b.state, expected)
                expected = step(expected)

    def test_independent_single_tick_run_and_intervention(self):
        row = install(1, 0)
        q = Lift(row)
        _, visits = replay(row, 1)
        turn = next(v for v in visits if v.direction and v.flag)
        branch = q.fork(turn)
        written = turn.tick+STROBE*stride(turn.mass)
        site = q.tap(turn.tap).site
        trajectory = {v.tick: v for v in visits if not v.mode}
        alternate = {v.tick: v for v in branch}
        # Moving suffix [site, 0] is closed because all higher rays are dark.
        x = sum(row[j] << (j-site) for j in range(site, 1))
        y = x
        for t in range(branch[-1].tick+1):
            if t == written:
                self.assertEqual(x & 1, 0)
                y ^= 1
            if t in trajectory:
                a = trajectory[t]
                self.assertEqual(x & 1, a.direction)
                self.assertEqual([(x >> (q.tap(j).site-site)) & 1 for j in range(a.mass+2)],
                                 [1]*a.mass+[0, 0])
            if t in alternate:
                self.assertEqual(x ^ y, 1)
                self.assertEqual(y & 1, alternate[t].direction)
            x ^= (x >> 1) | (x >> 2)
            y ^= (y >> 1) | (y >> 2)

    def test_bounds(self):
        row = install(1, 0)
        with self.assertRaises(ValueError):
            replay(row, -1)
        with self.assertRaises(ValueError):
            replay(row, 1, max_level=5)
        with self.assertRaises(ValueError):
            Lift(row).arm(0, 2)
        with self.assertRaises(ValueError):
            Lift(row).fork(replay(row, 0)[1][0])
