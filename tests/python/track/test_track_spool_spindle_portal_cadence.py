"""Finite and infinite supplies for the 15-tick register."""

from itertools import product
from unittest import TestCase, main

from research.track.spool import spindle_portal_cadence as cadence


def command(mode, state):
    a, b, c, d = map(int, state)
    result = c ^ ((a | b) if mode else 1-(a & b))
    side = d ^ (((1-b) ^ ((a ^ b) & c)) if mode else 1-((1-b) & (a ^ c)))
    return f"{a ^ (1-mode)}{b ^ (a ^ mode)}{result}{side}"


class Clocked(TestCase):
    def test_all_states(self):
        for mode, n in product(range(2), range(16)):
            state = f"{n:04b}"
            x = cadence.forever(mode, state)
            self.assertEqual((x.row.start, len(x.row.data), len(x.row.right)), (-6, 45, 31))
            _, run = cadence.replay(x, 16)
            expected = state
            for i, v in enumerate(run):
                self.assertEqual((v.mode, v.state), (mode ^ (i % 2), expected))
                expected = command(v.mode, v.state)
                self.assertEqual((v.output, v.following), (int(expected[2]), expected))
            self.assertEqual(expected, state)

    def test_gate_reread(self):
        for mode, n in product(range(2), range(16)):
            x = cadence.forever(mode, f"{n:04b}")
            _, normal = cadence.replay(x, 7)
            _, trial = cadence.replay(x, 7, flip=4)
            self.assertEqual(normal[:4], trial[:4])
            self.assertEqual(normal[4].output, trial[4].output)
            self.assertNotEqual(normal[5].state[2], trial[5].state[2])
            self.assertNotEqual(normal[5].output, trial[5].output)
            a, b = normal[4].state[:2]
            self.assertEqual(normal[6].state[3] != trial[6].state[3], a != b)

    def test_same_gate_with_a_finite_train(self):
        p = "1?1111111"
        row = cadence.finite(p, 1, 0, "0111")
        alt = cadence.finite(p, 0, 0, "0111")
        self.assertEqual(row.row.data[:-3], alt.row.data[:-3])
        self.assertEqual((row.row.data[-3:], alt.row.data[-3:]), ("100", "000"))
        self.assertEqual((len(row.row.data), row.delay), (6495, 4459))
        ref = cadence.forever(0, "0111")
        for change in (None, 3):
            _, visits = cadence.replay(row, 8, flip=change)
            _, baseline = cadence.replay(ref, 8, flip=change)
            for u, v in zip(visits, baseline):
                self.assertEqual(u.time, v.time+row.delay)
                self.assertEqual((u.mode, u.state, u.output, u.following),
                                 (v.mode, v.state, v.output, v.following))

    def test_carry_front(self):
        for a, b in product(range(2), repeat=2):
            spans = cadence.distances(a, b, 4)
            self.assertEqual(len(set(spans)), 4)
            self.assertEqual(spans, tuple(sorted(spans)))
            for j, dist in enumerate(spans):
                for visit in (1, 2):
                    _, x = cadence.carry(a, b, j, visit)
                    _, y = cadence.carry(a, b, j, visit, flip=True)
                    self.assertEqual((x.digit, x.sign), (visit % 2, 1-(a | b)))
                    self.assertEqual(x.before, y.before)
                    if dist % 2:
                        expected = x.digit ^ x.sign ^ ((dist//2+1) % 2)
                    else:
                        expected = x.before ^ (x.digit | (x.sign ^ (dist//2 % 2)))
                    self.assertEqual(x.written, expected)
                    self.assertEqual(x.written != y.written, bool(dist%2 or not x.digit))

    def test_gate_controlled_toggle(self):
        for a, b, j in product(range(2), range(2), range(1, 4)):
            for k in (3, 4, 6, 8):
                _, live = cadence.reuse(a, b, j, 1, k)
                if k % 2:
                    self.assertTrue(live.toggled)
                    continue
                _, trial = cadence.reuse(a, b, j, 1, k, flip=True)
                self.assertEqual(live.written, trial.written)
                self.assertNotEqual(live.read, trial.read)
                self.assertEqual(live.toggled, bool(live.read))
                self.assertEqual(trial.toggled, bool(trial.read))
                if not k % 4:
                    self.assertFalse(live.toggled)


if __name__ == "__main__":
    main()
