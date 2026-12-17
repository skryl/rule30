import unittest
from itertools import product

from research.penta_toll_swift.bell.penta_toll_swift_bell import advance, read
from research.penta_toll_swift.wake_pulse.penta_toll_swift_wake_pulse import (
    alarm, evaluate, path, replay, samples, SITES,
)


class WakePulseTests(unittest.TestCase):
    def test_path(self):
        self.assertEqual(path(0), 0)
        for j in (1, 8, 16, 91, 114, 842463):
            for t in (1 << j, (1 << (j+1))-1):
                self.assertEqual(t+path(t), j)
                self.assertGreaterEqual(path(t), -t)
                self.assertIn(path(t+1)-path(t), (-1, 0))

    def test_actual_first(self):
        for a, b in product(range(2), repeat=2):
            state = int.from_bytes(bytes([7]*3), 'little') ^ (a << 3) ^ (b << 5)
            reports = []
            for t in range(65541):
                j = t+path(t)
                if alarm(*(read(state, t, j+k) for k in (-2, -1, 0, -8))):
                    reports.append(t)
                state = advance(state, t, (1 << 24)-1)
            if a or b:
                self.assertEqual(reports[0], 65537 if a else 257)
                self.assertIn(reports[0]+2, reports)
                if not a:
                    self.assertIn(2049, reports)  # Column 11 is outside a doubled store.
            else:
                self.assertEqual(reports, [])

    def test_truth_tables(self):
        inputs = set(product(range(2), repeat=3))
        for (b, c, e), d in product(inputs, (0, 1, 2, 3, 16847632)):
            r = replay(b, c, e, d)
            self.assertEqual({row.inputs for row in r.gates}, inputs)
            self.assertEqual(len({(row.copies, row.output) for row in r.gates}), 8)
            self.assertEqual([row.offset-r.gates[0].offset for row in r.gates], list(range(0, 40, 5)))
            for row in r.gates:
                a, f, x = row.inputs
                self.assertEqual(row.copies, (1-a, 1-f))
                self.assertEqual(row.output, evaluate(r.polarity, a, f) ^ x)

    def test_alarm_change(self):
        for b, c, e in product(range(2), repeat=3):
            visits = replay(b, c, e).visits
            self.assertEqual(len(visits), 6)
            for v in visits:
                self.assertLess(v.offset, 10 << v.level)
                self.assertEqual(len(v.raw), 7+v.level)
                self.assertEqual(v.altered[0], "0")
                for a, z in zip(v.raw[2:], v.altered[2:]):
                    self.assertEqual(int(a) ^ int(z), v.before)

    def test_other_pulses(self):
        for e, j in product(range(2), SITES):
            cell = samples(1, 1, e)
            for start in range(40):
                if not cell(start, j-2):
                    continue
                old = cell(start, j)
                x = [0, 0, old]
                for u in range(1, 83):
                    t = start+u-1
                    raw = [cell(t, j-4), cell(t, j-3)] + x
                    x = [a ^ (b | c) for a, b, c in zip(raw, raw[1:], raw[2:])]
                    self.assertEqual(x[0], cell(t+1, j-2))
                    self.assertEqual(x[2] ^ cell(t+1, j), 1 if u == 1 else old)

    def test_invalid(self):
        for args in ((1, 1, 0, -1), (0, 1, 2), (1, 2, 0)):
            with self.assertRaises(ValueError):
                replay(*args)
        with self.assertRaises(ValueError):
            path(-1)


if __name__ == "__main__":
    unittest.main()
