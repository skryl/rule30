from itertools import product
from random import Random
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_decision import (
    ADD, QUAD, SHORT, TABLES, WEST, install, read, schedule,
)
from research.general.orbits.orbits import sample


class TestDecision(TestCase):
    def compare(self, ops, carry, *, trial=None, slow=False):
        row = install(ops, carry)
        self.assertEqual((row.left, row.right, len(row.data) % 20), (WEST, "0", 16))
        _, events = read(row, ops, trial=trial)
        if slow:
            self.assertEqual(read(row, ops, trial=trial, backend="python")[1], events)
        t, n, q = 0, 16, carry
        self.assertEqual(len(events), len(ops)+1)
        for j, op in enumerate(ops):
            e = events[j]
            self.assertEqual((e.op, e.tick, e.ray, e.value), (op, t, n, q))
            if op in ADD:
                self.assertIsNone(e.pin)
                self.assertIsNone(e.signal)
                q += int(op)
                t, n = t+228, n+336
                continue
            if op in SHORT:
                z = int((q == 0) == (op == "Z"))
                where = (t+6, t-n+4)
                t, n = t+92, n+137
            elif op in QUAD:
                a, b = map(int, op[1:])
                z = b ^ (a & q)
                where = (t+66, t-n-29)
                t, n = t+164, n+248
            else:
                z = int(op[min(q, 2)])
                where = (t+16, t-n+2)
                t, n = t+102, n+149
            self.assertEqual((e.pin, e.signal), (where, z))
            q = z ^ int(j == trial)
        e = events[-1]
        self.assertEqual((e.op, e.tick, e.ray, e.value), ("end", t, n, q))

    def test_tables(self):
        for op, q in product((*SHORT, *TABLES), (0, 1, 2, 7, 18)):
            ops = ["+1"]*(q-q%2)+[op, "F11", "+1", "010"]
            self.compare(ops, q%2, slow=q < 2)
            self.compare(ops, q%2, trial=len(ops)-4)

    def test_toffoli(self):
        for op, carry in product(sorted(QUAD), (0, 1)):
            ops = [op, "+1", "001", "F10", "Z"]
            self.compare(ops, carry, slow=True)
            self.compare(ops, carry, trial=0, slow=True)

    def test_opposite_on_whole_row(self):
        for op in (*SHORT, *TABLES):
            opposite = ({"P": "Z", "Z": "P"}.get(op)
                        or "".join("10"[int(b)] for b in op))
            for count, carry in ((0, 0), (0, 1), (3, 0)):
                script = ["+1"]*count + [op, "F10", "+1", "010"]
                row = install(script, carry)
                t, x = list(schedule(script))[count][4]
                script[count] = opposite
                other = install(script, carry)
                lo = min(row.start, other.start)-t
                probes = [(t, lo, t-lo+1)]
                a = sample(row, probes)[1][0]
                b = sample(other, probes)[1][0]
                self.assertEqual(int(a, 2) ^ int(b, 2), 1 << (t-x))
                tick = t+319
                probes = [(tick, lo-319, tick-lo+320)]
                self.assertEqual(sample(row, probes, flip=(t, x))[1],
                                 sample(other, probes)[1])

    def test_fixed_input(self):
        ops = ["010", "F11", "+1", "Z"]
        x, y = install(ops), install(ops, 1)
        self.assertEqual(x.start, y.start)
        self.assertEqual(int(x.data, 2) ^ int(y.data, 2), 1 << 9)
        for c in (0, 1):
            self.compare([], c)

    def test_mixed(self):
        rng = Random(192)
        for _ in range(6):
            ops = []
            for _ in range(4):
                ops.extend(["+1", rng.choice(tuple(ADD)), rng.choice((*SHORT, *TABLES)),
                            rng.choice(sorted(QUAD))])
            for c in (0, 1):
                self.compare(ops, c)
                self.compare(ops, c, trial=3)

    def test_reject(self):
        for op in ("F1", "F22", "1010", "+", "0Z", "X"):
            with self.assertRaises(ValueError):
                install([op])
        for ops in (["-1"], ["+1", "+1", "F11"]):
            with self.assertRaises(ValueError):
                read(install(ops), ops)
        with self.assertRaises(ValueError):
            install([], 2)
        for trial in (-1, 0, 2):
            with self.assertRaises(ValueError):
                read(install(["+1", "Z"]), ["+1", "Z"], trial=trial)
