import unittest

from research.double_relay.frame_pair.double_relay_frame_pair import (BIAS, CODE, LEAVE, TURN, State, count, dispatch,
                                     encode, fields, install, observe, pack, plan,
                                     record, replay, step)
from research.general.orbits.orbits import sample


class PairTests(unittest.TestCase):
    def test_free_binary_operands(self):
        self.assertEqual(len(CODE), 32)
        seen = set()
        for x, y in [(x, y) for x in range(4) for y in range(8)]+[(4, 12), (5, 13), (2, 14)]:
            m = install(x, y)
            t = replay(m)
            self.assertEqual(len(t.frames), count(x.bit_length(), max(1, y.bit_length()-1)))
            self.assertEqual(tuple(observe(m.row)), t.frames)
            self.assertEqual(t.reports, tuple(r for f in t.frames for r in f.emit()))
            self.assertEqual(len(t.writes), x)
            state = State("even", x, y)
            for r in t.reports:
                self.assertEqual(r[1:], dispatch(state))
                seen.add(r.pc)
                if r.pc == "shrink":
                    self.assertFalse(r.zero)
                    self.assertEqual(state.y, y+1)
                if r.pc == "grow":
                    self.assertEqual(state.y, y)
                state = step(state)
            halt = (x+y.bit_count()) % 2
            self.assertEqual(state, State("halt" if halt else "spin", 0, 0))
            self.assertEqual(t.temporal, t.date if halt else None)
            self.assertEqual(t.spatial, t.temporal)
            self.assertEqual(t.missing, t.date+1 if halt else None)
        self.assertEqual(seen, set(CODE)-{"spin", "halt"})

    def test_separate_input_fields(self):
        for x in range(8):
            for y in (0, 1, 5, 8, 13):
                xs, ys = fields(pack(x, y, rank=3))
                self.assertEqual(xs, tuple((x >> i) & 1 for i in range(3)))
                self.assertEqual(ys, tuple((y >> i) & 1 for i in range(y.bit_length())))
                program = tuple(plan(xs, ys))
                self.assertEqual(program.index(LEAVE), 7)
                self.assertEqual(program[:7].count(TURN), x)
                self.assertEqual(program[:7], tuple(plan(xs, ()))[:7])
                self.assertEqual(program[7:], tuple(plan((0, 0, 0), ys))[7:])
                self.assertIn(BIAS+(y % 4), program)
        m = install(3, 6, rank=3)
        self.assertEqual(m, encode(pack(3, 6, rank=3)+(0, 0)))
        self.assertEqual(install(0, 0), encode(()))

    def test_single_pc_intervention(self):
        m = install(3, 6)
        t = replay(m)
        self.assertEqual(t.temporal, 23908)
        self.assertEqual([p.edit for p in t.writes], [(89, 12143), (232, 12044), (375, 11945)])
        self.assertEqual([p.pc for p in t.writes], ["grow", "shrink", "grow"])
        for i, d in enumerate(t.writes):
            v = replay(m, edits=(i,))
            self.assertIsNone(v.temporal)
            self.assertEqual(v.edits, (d.edit,))
            self.assertEqual(v.column[:d.edit[0]+1], t.column[:d.edit[0]+1])
            for f, g in zip(t.frames, v.frames):
                self.assertEqual(f[:3], g[:3])
                self.assertEqual(f.pins[1:], g.pins[1:])
                self.assertEqual(f.q ^ g.q, int(f.tick > d.edit[0]))
            j = next(j for j, r in enumerate(t.reports) if r.tick == d.edit[0]+2)
            self.assertEqual(t.reports[:j], v.reports[:j])
            self.assertEqual({t.reports[j].pc, v.reports[j].pc}, {"grow", "shrink"})
            self.assertEqual({t.reports[j].zero, v.reports[j].zero}, {None, False})
            a = State(d.pc, 2-i, 6+d.selector)
            p = v.writes[i]
            b = State(p.pc, 2-i, 6+p.selector)
            self.assertEqual((a.y, b.y), (step(b).y, step(a).y))
            for r in v.reports[j:]:
                self.assertEqual(r[1:], dispatch(b))
                b = step(b)
            self.assertEqual(b, State("spin", 0, 0))

    def test_raw_samples(self):
        m = install(2, 1)
        for edits in ((), (0,), (1,), (0, 1)):
            t = replay(m, edits=edits)
            observations = {(i, 2, 1): v for i, v in enumerate(t.column)}
            for f in t.frames:
                for request, v in zip(f.requests(), f.pins):
                    observations[request] = v
            f = next(f for f in t.frames if f.code >= BIAS)
            k, s = f.tick, f.site
            b, l = divmod(f.code-BIAS, 2)
            observations[k+104, s-90, 1] = str(l)
            observations[k+117, s-99, 1] = str(b)
            observations[k+117, s-81, 1] = str(f.q ^ l)
            observations[k+128, s-88, 1] = str(f.q ^ l ^ b)
            observations[k+130, s-90, 1] = str(f.q ^ l ^ b)
            observations[k+143, s-99, 1] = str(f.q ^ l ^ b)
            for p in t.writes:
                k, s = p.frame.tick, p.frame.site
                observations[k+89, s-61, 1] = str(p.sign)
                observations[k+91, s-63, 1] = str(p.selector)
                observations[k+102, s-70, 1] = str(1-p.selector)
                observations[k+143, s-99, 1] = str(1-p.selector)
            keys = sorted(observations)
            _, result = sample(m.row, keys, "python", flips=t.edits)
            self.assertEqual(result, [observations[k] for k in keys])

    def test_invalid(self):
        for x, y in ((-1, 0), (0, -1)):
            with self.assertRaises(ValueError):
                install(x, y)
        with self.assertRaises(ValueError):
            install(3, 0, rank=1)
        with self.assertRaises(ValueError):
            encode([1, 2])
        with self.assertRaises(ValueError):
            record(16)
        m = install(1, 0)
        for edits in ((0, 0), (1,), (-1,)):
            with self.assertRaises(ValueError):
                replay(m, edits=edits)


if __name__ == "__main__":
    unittest.main()
