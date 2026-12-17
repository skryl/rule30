"""Independent binary tag and arithmetic checks for both Cross tables."""
import itertools
import unittest

from research.double_relay.bobbin_cross.double_relay_bobbin_cross import (
    A, B, CANCEL, Control, FREE, State, X, Y, diagnostic, prescribe, replay,
)


class Cross(unittest.TestCase):
    def test_arbitrary_table(self):
        for a, b in itertools.product(range(4), repeat=2):
            c = Control(a, b)
            self.assertEqual(len(c.program.rules), 8)
            for x, y in itertools.product(range(4), repeat=2):
                state = State(0, x, y)
                rows = list(replay(x, y, 2, c))
                if not (x or y):
                    self.assertEqual(rows, [])
                    continue
                raw = list(c.program.states(state.first, rows[-1].end))
                for r in rows:
                    self.assertEqual(raw[r.start], (4*r.state.p, r.state.first))
                    self.assertEqual(raw[r.start+len(r.state.first)], (4*r.mid.p, r.mid.second))
                    self.assertEqual(raw[r.end], (4*r.after.p, r.after.first))

    def test_exhaustion(self):
        for x, y in itertools.product(range(1, 14), repeat=2):
            d = abs(x-y)
            if d == 0:
                for r in replay(x, y, 4, CANCEL):
                    self.assertEqual(r.after.p, 0)
                    self.assertEqual(r.after.x, r.after.y)
                    self.assertGreaterEqual(r.after.x, 2*r.state.x)
                continue
            k = (d & -d).bit_length() - 1
            rows = list(replay(x, y, k+3, CANCEL))
            self.assertEqual(len(rows), k+2)
            self.assertEqual(abs(rows[k].state.x-rows[k].state.y), 5**k*(d >> k))
            self.assertEqual(rows[-1].state.y, 0)
            self.assertEqual(rows[-1].after, State(1, 0, 0))
            self.assertEqual(rows[-1].end-rows[-2].end, 8*rows[-1].state.x)
        self.assertEqual(list(replay(9, 1, 7, CANCEL))[-1].end, 5892)

    def test_edit(self):
        for m in range(1, 30):
            n = 5*m//2
            natural, edited = diagnostic(m, m, 1), diagnostic(m, m, 0)
            self.assertEqual(natural[1], (0, X*n+Y*n))
            self.assertEqual(edited[0][1], A*(m-1)+B*n)
            self.assertEqual(edited[1], (4, X*((5*(m-1)+1)//2)))
            self.assertEqual(diagnostic(m+1, m, 0)[1], natural[1])
            self.assertEqual(diagnostic(m+1, m, 1)[1][0], 4)

    def test_independent(self):
        controls = tuple(itertools.product(range(2), repeat=2))
        for k in range(6):
            seeds = set()
            for f in itertools.product(controls, repeat=k):
                x, y = prescribe(f)
                self.assertTrue(0 < x <= 2**k and 0 < y <= 2**k)
                seeds.add((x, y))
                s = State(0, x, y)
                for command in f:
                    self.assertEqual(s.choices, command)
                    s = s.turn()
            self.assertEqual(len(seeds), 4**k)

    def test_normalized_difference(self):
        for x, y in itertools.product(range(1, 9), repeat=2):
            s = State(0, x, y)
            for _ in range(40):
                t = s.turn()
                d = s.x-s.y//(3 if s.p else 1)
                z = t.x-t.y//(3 if t.p else 1)
                self.assertEqual(2*z, 5*(3 if s.p else 1)*d+t.p-s.p)
                self.assertGreaterEqual(min(t.x, t.y), 2*min(s.x, s.y))
                if x != y:
                    self.assertGreater(abs(z), abs(d))
                s = t

    def test_probes(self):
        for x, y in itertools.product(range(1, 6), repeat=2):
            events = list(replay(x, y, 3))
            raw = FREE.program.states(State(0, x, y).first, events[-1].end)
            checks = {i: e.state.p for e in events for i in e.probes}
            for i, (p, w) in enumerate(raw):
                if i in checks:
                    self.assertEqual(int(w[0]), checks[i])
                    self.assertTrue(FREE.program.rules[p])
        self.assertEqual([r.probes for r in replay(2, 1, 3)],
                         [(21, 30), (93, 130), (645, 794)])

    def test_invalid(self):
        self.assertRaises(ValueError, list, replay(-1, 2, 1))
        self.assertRaises(ValueError, Control, 1, -1)
        self.assertRaises(ValueError, diagnostic, 0, 1, 0)
        self.assertRaises(ValueError, prescribe, [(1, 2)])


if __name__ == "__main__":
    unittest.main()
