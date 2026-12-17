import unittest

from research.double_relay.fold.double_relay_fold import State, dispatch, step, tape
from research.double_relay.frame.double_relay_frame import (EVEN, JUDGE, ODD, count, install, observe, plan,
                                record, replay)
from research.general.orbits.orbits import sample


class FrameTests(unittest.TestCase):
    def test_four_simultaneous_sites_and_source(self):
        dates = {}
        for y in range(16):
            m = install(y)
            t = replay(m)
            w = max(1, y.bit_length()-1)
            self.assertEqual(t.date, dates.setdefault(w, t.date))
            self.assertEqual(m.geometry.capacity, 11*count(w))
            self.assertEqual(len(t.frames), count(w))
            self.assertEqual(len(t.writes), w)
            self.assertEqual(tuple(observe(m.row)), t.frames)
            self.assertEqual(t.reports, tuple(r for f in t.frames for r in f.emit()))
            self.assertEqual(len(t.reports), len(tape(0, y)))
            state = State("first", 0, y)
            for r in t.reports:
                self.assertEqual(r[1:], dispatch(state))
                state = step(state)
            halt = y.bit_count() % 2
            self.assertEqual(state, State("halt" if halt else "spin", 0, 0))
            self.assertEqual(t.temporal, t.date if halt else None)
            self.assertEqual(t.spatial, t.temporal)
            self.assertEqual(t.missing, t.date+1 if halt else None)
            for i, f in enumerate(t.frames):
                self.assertEqual((f.tick, f.site), (143*i, m.geometry.site-99*i))
                self.assertEqual(f.code == JUDGE, i+1 == count(w))
            for j, d in enumerate(t.writes):
                q = (y % (2 << j)).bit_count() % 2
                b = (y >> (j+1)) & 1
                self.assertEqual((d.frame.code, d.frame.q, d.sign, d.sent),
                                 (EVEN+b, q, q ^ b, q ^ b))

    def test_canonical_layout_uses_literal_copies(self):
        for w in range(2, 8):
            low = [0]*(w-1)+[1]
            p = list(plan(low))
            self.assertEqual(len(p), count(w))
            seen = set()
            for i in range(w-1):
                high = low[:]
                high[i] = 1
                v = list(plan(high))
                changed = {j for j, (a, b) in enumerate(zip(p, v)) if a != b}
                self.assertFalse(seen & changed)
                seen.update(changed)
                self.assertEqual(len(changed), 2*(1 << i)-1)
                self.assertTrue(all(p[j] ^ v[j] == 1 for j in changed))
        for code in range(8):
            r = record(code)
            self.assertEqual(len(r), 11)
            self.assertEqual(r[:3], r[3:6][::-1])

    def test_edited_raw_trace_and_opcode(self):
        m = install(13)
        t = replay(m)
        self.assertEqual(t.temporal, 31773)
        self.assertEqual([d.edit for d in t.writes], [(557, 15834), (1272, 15339), (1558, 15141)])
        for i, d in enumerate(t.writes):
            v = replay(m, edits=(i,))
            self.assertEqual(v.edits, (d.edit,))
            self.assertEqual(t.column[:d.edit[0]+1], v.column[:d.edit[0]+1])
            self.assertIsNone(v.temporal)
            for f, g in zip(t.frames, v.frames):
                self.assertEqual(f[:3], g[:3])
                self.assertEqual(f.q ^ g.q, int(f.tick > d.edit[0]))
            first = next(j for j, r in enumerate(t.reports) if r.tick == d.edit[0]+2)
            self.assertEqual(t.reports[:first], v.reports[:first])
            self.assertEqual({t.reports[first].pc, v.reports[first].pc}, {"add", "keep"})
            self.assertEqual({t.reports[first].zero, v.reports[first].zero}, {None, True})
            balance = 13 >> (i+2)
            state = State(v.writes[i].pc, balance, 0)
            for r in v.reports[first:]:
                self.assertEqual(r[1:], dispatch(state))
                state = step(state)
            self.assertEqual(state, State("spin", 0, 0))

    def test_independent_raw_samples(self):
        m = install(6)
        for edits in ((), (0,), (1,), (0, 1)):
            t = replay(m, edits=edits)
            observations = {(i, 2, 1): v for i, v in enumerate(t.column)}
            for f in t.frames:
                for request, v in zip(f.requests(), str(f.q)+f"{f.code:03b}"):
                    observations[request] = v
            for d in t.writes:
                f = d.frame
                s, k = f.site, f.tick
                observations[k+117, s-99, 1] = str(f.code-EVEN)
                observations[k+117, s-81, 1] = str(f.q)
                observations[k+128, s-88, 1] = str(d.sign)
                observations[k+130, s-90, 1] = str(d.sent)
                observations[k+143, s-99, 1] = str(d.sent)
            keys = sorted(observations)
            _, result = sample(m.row, keys, "python", flips=t.edits)
            self.assertEqual(result, [observations[k] for k in keys])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            install(-1)
        for bs in ([], [2], [1, 0], [0, 1, 0]):
            with self.assertRaises(ValueError):
                list(plan(bs))
        with self.assertRaises(ValueError):
            record(8)
        m = install(0)
        for edits in ((0, 0), (1,), (-1,)):
            with self.assertRaises(ValueError):
                replay(m, edits=edits)


if __name__ == "__main__":
    unittest.main()
