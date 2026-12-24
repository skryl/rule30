import unittest

from research.queue_dial.marks.queue_dial_marks import (
    ENTRY, EXAMPLE3, PROGRAM, TRANSFER, Reader, State, gap, observe, replay, seed, step,
)


class Marks(unittest.TestCase):
    def test_literal_rows(self):
        for n in range(5):
            row = seed(n, -41)
            bits = int(row.data, 2)
            lo, hi = row.start-50, 9
            for t, raw in enumerate(row.cone(lo, hi, 50)):
                highs = [i+lo for i, b in enumerate(raw) if b]
                self.assertEqual(highs[-1], -41+t)
                self.assertEqual(gap(bits), highs[-1]-highs[-2])
                self.assertEqual(gap(bits) == 1, ((1 << n)+t) % 2 == 1)
                bits = step(bits)

    def test_all_start_phases(self):
        # Test the two register operations from every phase through
        # age 64 against an isolated one's independently evolved spacings.
        bits, raw = 1, [None]
        for _ in range(400):
            bits = step(bits)
            raw.append(gap(bits))
        for n in range(7):
            for op in ("incX", "decX"):
                for s in range(1, 65):
                    cmd = (op, 1) if op == "incX" else (op, 1, 2)
                    r = Reader((cmd, ("halt",), ("halt",)), 0)
                    r.advance(raw[1 << n])
                    for t in range(s+1, len(raw)):
                        result = r.advance(raw[t])
                        if result is not None:
                            break
                    state = State(0, n, 0).step(r.table)
                    self.assertEqual(result, State(state.pc, raw[1 << state.x], 1))
                    if op == "decX" and n == 0:
                        self.assertEqual(t, s+1)
                    else:
                        p = 1 << (n+int(op == "incX"))
                        self.assertEqual(t, s+2*p-s % p)

    def test_transfer(self):
        _, trail, alarm, rows = replay(TRANSFER, 0, 5, 600, -37)
        self.assertEqual((rows, alarm), (450, 449))
        self.assertEqual(trail[-1], (449, State(4, 5, 0)))
        self.assertIn(State(2, 0, 5), [s for _, s in trail])

    def test_fixed_table(self):
        self.assertEqual((len(PROGRAM), ENTRY), (719, 3))
        _, trail, alarm, rows = replay(PROGRAM, ENTRY, 7, 2048, -11)
        self.assertEqual((len(trail), alarm, rows), (19, None, 2049))
        self.assertEqual(trail[-1], (1408, State(23, 8, 0)))

    def test_nested_rows(self):
        # Two executions can see the identical raw suffix with
        # different external history and opposite halt behavior.
        a, b = seed(0), seed(1)
        self.assertEqual(step(int(a.data, 2)), int(b.data, 2))
        _, _, left, _ = replay(EXAMPLE3, 0, 0, 128)
        _, _, right, _ = replay(EXAMPLE3, 0, 1, 128)
        self.assertEqual((left, right), (None, 5))

    def test_armed_pair(self):
        for n in range(4):
            _, alarm, _ = observe((("halt",),), 0, seed(n), 8)
            self.assertEqual(alarm, int(n > 0))

    def test_order_relabelling(self):
        # Every transient and persistent mark is a previously seen
        # value or one. A strictly increasing renaming fixing one
        # preserves all decisions in this controller.
        def rename(z):
            return None if z is None else 3*z*z-2

        a, b = Reader(TRANSFER, 0), Reader(TRANSFER, 0)
        bits, seen = int(seed(4).data, 2), {1, None}
        for _ in range(450):
            z = gap(bits)
            seen.add(z)
            a.advance(z)
            b.advance(rename(z))
            self.assertTrue(set(a.registers+[a.temp]) <= seen)
            self.assertEqual((a.mode, a.pc), (b.mode, b.pc))
            self.assertEqual([rename(q) for q in a.registers], b.registers)
            self.assertEqual(rename(a.temp), b.temp)
            bits = step(bits)
        self.assertEqual(a.mode, "halted")

    def test_unbounded_increment_prefix(self):
        _, trail, alarm, _ = replay((("incX", 0),), 0, 0, 2048, 77, stride=61)
        self.assertIsNone(alarm)
        self.assertGreaterEqual(trail[-1][1].x, 8)
