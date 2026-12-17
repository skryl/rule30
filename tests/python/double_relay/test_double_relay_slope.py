import unittest

from research.double_relay.slope.double_relay_slope import (CODE, State, amount, base, dispatch, install,
                                observe, replay, step)
from research.general.orbits.orbits import sample


class SlopeTests(unittest.TestCase):
    def test_program_and_ordinary_labels(self):
        self.assertEqual(len(CODE), 40)
        seen = set()
        inputs = [(x, y) for x in (0, 1) for y in range(6)]
        for x, y in inputs+[(0, 8), (0, 9), (2, 0), (3, 12)]:
            m = install(x, y)
            t = replay(m)
            self.assertEqual(tuple(observe(m.row)), t.frames)
            self.assertEqual(t.reports, tuple(r for f in t.frames for r in f.emit()))
            state = State("even", x, y)
            states = {}
            for r in t.reports:
                seen.add(state.pc)
                states[r.tick] = state
                self.assertEqual(dispatch(state), r[1:])
                state = step(state)
            answer = (x+y.bit_count()) % 2
            self.assertEqual(state, State("halt" if answer else "spin", 0, 0))
            self.assertEqual(t.temporal, t.date if answer else None)
            self.assertEqual(t.spatial, t.temporal)
            self.assertEqual(t.missing, t.date+1 if answer else None)
            for i, u in enumerate(t.transfers()):
                n, q = u.x, u.write.mode
                self.assertEqual(n, y >> (i+2))
                self.assertEqual(u.y, amount(n, q))
                self.assertEqual(states[u.write.frame.tick+130], State(u.write.pc, n, 0))
                next_tick = min(k for k in states if k >= u.first.tick)
                self.assertEqual(states[next_tick], State("first" if q else "low_first", 0, u.y))
            for g in t.gates:
                ops = [CODE[r.pc][0] for r in g.frame.emit()]
                self.assertEqual(g.units, ops.count("decY" if g.frame.code == base.DEBIT else "incY"))
                self.assertEqual(g.phases, tuple(r.tick-g.frame.tick for r in g.frame.emit()))
        self.assertEqual(seen, set(CODE)-{"halt", "spin"})

    def test_alternating_amplitude(self):
        m = install(0, 28)
        t = replay(m)
        v = replay(m, edits=(0,))
        self.assertEqual(t.temporal, 73529)
        self.assertIsNone(v.temporal)
        self.assertEqual((len(t.reports), len(v.reports)), (119, 128))
        self.assertEqual(v.edits, ((1272, 36657),))
        self.assertEqual(t.column[:1273], v.column[:1273])
        self.assertEqual([d.y for d in t.transfers()], [7, 7, 1])
        self.assertEqual([d.y for d in v.transfers()], [15, 3, 3])
        for i, (a, b) in enumerate(zip(t.transfers(), v.transfers(), strict=True)):
            self.assertEqual(a.x, b.x)
            self.assertEqual(a.write.mode, i % 2)
            self.assertNotEqual(a.write.mode, b.write.mode)
            self.assertEqual(abs(a.y-b.y), a.x+1)
            self.assertEqual(abs(a.y-b.y), 1 << (3-i))
        for f, g in zip(t.frames, v.frames):
            self.assertEqual(f[:3], g[:3])
            self.assertEqual(f.pins[1:], g.pins[1:])
            self.assertEqual(f.q ^ g.q, int(f.tick > 1272))

    def test_same_zero_y_and_same_x_before_edit(self):
        m = install(1, 9)
        t = replay(m)
        for i, w in enumerate(t.writes):
            u = replay(m, edits=(i,))
            j = next(k for k, r in enumerate(t.reports) if r.tick == w.frame.tick+130)
            self.assertEqual(t.reports[:j], u.reports[:j])
            s = State("even", 1, 9)
            for _ in range(j):
                s = step(s)
            self.assertEqual(s, State(w.pc, 9 >> (i+2), 0))
            self.assertNotEqual(w.pc, u.writes[i].pc)
            state = State(u.writes[i].pc, s.x, s.y)
            for r in u.reports[j:]:
                self.assertEqual(r[1:], dispatch(state))
                state = step(state)
            self.assertEqual(state, State("spin", 0, 0))
            self.assertIsNone(u.temporal)

    def test_gate_samples_against_independent_orbit(self):
        m = install(0, 8)
        for edits in ((), (0,)):
            t = replay(m, edits=edits)
            observations = {(i, 2, 1): v for i, v in enumerate(t.column)}
            for f in t.frames:
                for key, v in zip(f.requests(), f.pins):
                    observations[key] = v
            for g in t.gates:
                k, s = g.frame.tick, g.frame.site
                observations[k+104, s-72, 1] = str(g.first)
                observations[k+117, s-81, 1] = str(g.second)
            for w in t.writes:
                k, s = w.frame.tick, w.frame.site
                observations[k+128, s-88, 1] = str(w.sign)
                observations[k+130, s-90, 1] = str(w.mode)
                observations[k+143, s-99, 1] = str(w.mode)
            keys = sorted(observations)
            _, values = sample(m.row, keys, "python", flips=t.edits)
            self.assertEqual(values, [observations[k] for k in keys])

    def test_invalid(self):
        m = install(0, 0)
        for edits in ((0, 0), (1,), (-1,)):
            with self.assertRaises(ValueError):
                replay(m, edits=edits)


if __name__ == "__main__":
    unittest.main()
