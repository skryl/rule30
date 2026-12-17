import unittest

from research.double_relay.skip.double_relay_skip import (CLOSE, CODE, EXIT, FINISH, IDLE, LAST, TURN, Frame, State,
                               count, dispatch, encode, fields, install, observe, pack,
                               plan, record, replay, step, tally)
from research.general.orbits.orbits import sample


class SkipTests(unittest.TestCase):
    def check_source(self, state, reports):
        for r in reports:
            self.assertEqual(dispatch(state), r[1:])
            state = step(state)
        self.assertIn(state.pc, ("halt", "spin"))
        self.assertEqual((state.x, state.y), (0, 0))
        return state.pc

    def test_instruction_table_and_both_rates(self):
        self.assertEqual(len(CODE), 19)
        seen = set()
        tags = set()
        for x in range(5):
            for y in range(64):
                xs, ys = fields(pack(x, y))
                codes = tuple(plan(xs, ys))
                self.assertEqual(len(codes), count(x.bit_length(), y.bit_length()))
                self.assertEqual(codes.count(TURN), x)
                self.assertEqual(codes[-1], FINISH)
                self.assertNotIn(FINISH, codes[:-1])
                tags.update(codes)
                q = 0
                emitted = []
                for i, c in enumerate(codes):
                    f = Frame(143*i, -99*i, c, q)
                    emitted.extend(f.emit())
                    d = record(c)[-1]
                    q = ((d-q) % 4) // 2
                self.assertEqual([r.tick for r in emitted], sorted({r.tick for r in emitted}))
                state = self.check_source(State("probe0", x, y), emitted)
                seen.update(r.pc for r in emitted)
                n = y >> (x & 1)
                while n >= 2:
                    n >>= 1+(n & 1)
                self.assertEqual(q, n)
                self.assertEqual(state, "halt" if n else "spin")
        self.assertEqual(seen, set(CODE)-{"halt", "spin"})
        self.assertEqual(tags, set(range(20)))

    def test_installed_rows_and_trim(self):
        for x, y in ((0, 0), (1, 0), (0, 1), (0, 2), (1, 3), (2, 4)):
            m = install(x, y)
            t = replay(m)
            self.assertEqual(tuple(observe(m.row)), t.frames)
            self.assertEqual(t.reports, tuple(r for f in t.frames for r in f.emit()))
            end = self.check_source(State("probe0", x, y), t.reports)
            self.assertEqual(t.temporal, t.date if end == "halt" else None)
            self.assertEqual(t.temporal, t.spatial)
            self.assertEqual(t.missing, t.date+1 if end == "halt" else None)
            for j, v in enumerate(t.levels()):
                self.assertEqual(v.y, y >> (j+v.frame.q))
                self.assertEqual(v.y, tally(r for r in t.reports if r.tick >= v.frame.tick))
                self.assertEqual(bool(v.reports), not v.frame.q)
        self.assertEqual(encode(pack(1, 2, rank=3)+(0, 0)), install(1, 2, rank=3))
        self.assertEqual(tuple(plan((0, 0), ())), (IDLE, IDLE, IDLE, 13, 16, EXIT+1, FINISH))

    def test_repeated_opposite_strips_from_one_write(self):
        m = install(1, 7)
        t = replay(m)
        self.assertIsNone(t.temporal)
        self.assertEqual([d.y for d in t.levels()], [3, 3, 0])
        self.assertEqual([len(d.reports) for d in t.levels()], [0, 9, 0])
        self.assertEqual([w.edit for w in t.writes], [(141, 28167), (2286, 26682), (2715, 26385)])
        self.assertEqual(len(t.reports), 31)
        for i, w in enumerate(t.writes):
            v = replay(m, edits=(i,))
            self.assertEqual(v.temporal, 55368)
            self.assertEqual(v.edits, (w.edit,))
            self.assertEqual(t.column[:w.edit[0]+1], v.column[:w.edit[0]+1])
            self.assertEqual([r for r in v.reports if r.tick <= w.edit[0]],
                             [r for r in t.reports if r.tick <= w.edit[0]])
            for a, b in zip(t.frames, v.frames, strict=True):
                self.assertEqual(a[:3], b[:3])
                self.assertEqual(a.pins[1:], b.pins[1:])
                self.assertEqual(a.q ^ b.q, int(a.tick > w.edit[0]))
            for j, (a, b) in enumerate(zip(t.levels(), v.levels(), strict=True)):
                if j < i:
                    self.assertEqual(a, b)
                    continue
                self.assertEqual({a.y, b.y}, {7 >> j, 7 >> (j+1)})
                self.assertEqual(b.y, tally(r for r in v.reports if r.tick >= b.frame.tick))
                self.assertNotEqual(bool(a.reports), bool(b.reports))
            if i == 0:
                self.assertEqual([d.y for d in v.levels()], [7, 1, 1])
                self.assertEqual([len(d.reports) for d in v.levels()], [18, 0, 3])
                self.assertEqual(len(v.reports), 23)
                self.assertEqual(t.reports[1].destination, "preA")
                self.assertEqual(v.reports[1].destination, "first")
                state = State("probe0", 0, 7)
            else:
                self.assertTrue(CLOSE <= w.frame.code < TURN)
                state = State("first", 0, 7 >> (i+v.writes[i].mode))
            self.assertEqual(self.check_source(state, (r for r in v.reports if r.tick > w.edit[0])),
                             "halt")

    def test_reset_and_raw_samples(self):
        m = install(1, 2)
        t = replay(m)
        v = replay(m, edits=(0,))
        self.assertEqual(t.column, v.column)
        self.assertEqual(t.frames[-2].code, LAST)
        self.assertEqual(t.frames[-2:], v.frames[-2:])
        self.assertEqual([z.y for z in t.levels()], [1, 1])
        self.assertEqual([z.y for z in v.levels()], [2, 1])
        for a in (t, v):
            observations = {(i, 2, 1): v for i, v in enumerate(a.column)}
            for f in a.frames:
                observations.update(zip(f.requests(), f.pins))
            for w in a.writes:
                k, s = w.edit
                observations[k, s, 1] = str(w.sign)
                observations[k+2, s-2, 1] = str(w.mode)
            keys = sorted(observations)
            _, values = sample(m.row, keys, "python", flips=a.edits)
            self.assertEqual(values, [observations[k] for k in keys])

    def test_invalid(self):
        m = install(1, 0)
        for edits in ((0, 0), (1,), (-1,)):
            with self.assertRaises(ValueError):
                replay(m, edits=edits)
        for c in (-1, 20):
            with self.assertRaises(ValueError):
                record(c)


if __name__ == "__main__":
    unittest.main()
