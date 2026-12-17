"""Independent raw cones for GridWireLimits and its imported constructions."""

from itertools import product
from random import Random
import unittest

from research.general.grid_wire import grid_wire as g


def words(n):
    return map("".join, product("01", repeat=n))


class GridWireTest(unittest.TestCase):
    def test_cone(self):
        for w in words(3):
            y = g.Cone(-1, 1, int(w[::-1], 2))
            a, b, c = g.binary(w)
            self.assertEqual(y.step()[0], a ^ (b | c))
            with self.assertRaises(IndexError):
                _ = y.step()[1]
            with self.assertRaises(ValueError):
                y.step().step()

    def test_fixed_or(self):
        for n in (0, 1, 2, 17, 193, 1024):
            w = "0" * n + "10101"
            rows = list(g.run(g.alternating(w), 2 * n, -31 - 2 * n, -31))
            self.assertFalse(any(y[-31] for y in rows[:-1]))
            self.assertEqual(rows[-1][-31], 1)
            for k in sorted({0, 1 if n else 0, n // 2, n}):
                y = rows[2 * (n - k)]
                self.assertEqual(y[-31 - 2 * k], 1)
                self.assertEqual(y.flip(-31 - 2 * k).advance(2 * k)[-31], 0)
        self.assertFalse(any(y[-31] for y in g.run(g.alternating(""), 1024, -31, -31)))

    def test_restored_payload(self):
        for size in range(6):
            n = 4**size
            for w in words(size):
                x = g.alternating("0" * n + "1" + w + "110")
                y = next(g.run(x, 2 * n, -31 - 2 * size, -30)).advance(2 * n)
                self.assertEqual(tuple(y[-31 - 2 * i] for i in range(size + 1)), g.binary("1" + w))
                self.assertTrue(all(y[-30 - 2 * i] for i in range(size + 1)))

    def test_live_counter(self):
        for n, data in product((0, 1, 8, 19, 65), words(3)):
            start = g.value(*g.binary(data))
            rows = list(g.run(g.count_start(n, data, "0111001010"), 4 * n, -36 - 4 * n, -30))
            self.assertFalse(any(y[-31] for y in rows[:-1]))
            for t in range(n + 1):
                r = -31 - 4 * (n - t)
                y = rows[4 * t]
                m, a, b, u, c, d = y.read(r, 6)
                self.assertEqual((m, a, u), (1, 1, 1))
                self.assertEqual(g.value(b, c, d), (start - t) % 8)
                if t != n:
                    for bit in (0, 1):
                        z = y.replace(r - 2, bit).advance(4)
                        self.assertEqual(z[r], c ^ (1 - bit))
                        self.assertEqual(z[r - 1], d ^ (bit & c))

    def test_blank_carrier(self):
        for t, y in enumerate(g.run(g.carrier(""), 512)):
            self.assertEqual(y[1], t % 2)
            self.assertEqual(g.delay(y), (1, 1, 2, 2)[t % 4])
            self.assertEqual(y[0], (1, 1, 0, 1)[t % 4])
            self.assertFalse(g.lit(y))

    def test_first_interruption(self):
        rng = Random(30)
        for k in range(128):
            tail = "".join(rng.choices("01", k=35))
            rows = list(g.run(g.carrier("0" * k + "1" + tail), k + 14))
            self.assertEqual(next(t for t in range(k + 1) if rows[t][1] == rows[t + 1][1]), k)
            self.assertEqual(next(t for t in range(k + 1) if g.delay(rows[t]) == g.delay(rows[t + 2])), k)
            self.assertFalse(any(map(g.lit, rows[: k + 4])))
            self.assertTrue(g.lit(rows[k + (4 if k % 4 in (1, 2) else 10)]))

    def test_feedback_paths(self):
        rng = Random(31)
        rows = list(g.run(g.carrier("".join(rng.choices("01", k=512))), 512))
        seen = set()
        for t, y in enumerate(rows[:-2]):
            lag = g.delay(y)
            other = y.flip(1)
            self.assertEqual(rows[t + lag][1], y[1] ^ g.operand(y))
            self.assertNotEqual(other.advance(lag)[1], rows[t + lag][1])
            self.assertEqual(g.delay(other.step()), 3 - g.delay(rows[t + 1]))
            if lag == 2:
                mid = 2 if y[0] else 0
                seen.add(mid)
                self.assertNotEqual(other.step()[mid], rows[t + 1][mid])
                self.assertNotEqual(rows[t + 1].flip(mid).step()[1], rows[t + 2][1])
        self.assertEqual(seen, {0, 2})

    def test_peres_pair(self):
        for m, data in product((0, 1, 2, 7, 18), words(3)):
            base = g.binary(data)
            k, first, second, signal = g.report(m, data, "01101")
            self.assertEqual(k, 112 * m + 5)
            self.assertEqual(first, g.peres(*base))
            self.assertEqual(second, g.peres(*first))
            self.assertEqual(signal[k + 2], base[0])
            self.assertEqual(signal[k + 3], 1 - first[1])
            self.assertEqual(signal[k + 4], first[2])

    def test_intermediate_cell_and_register(self):
        m = 1
        k = 112 * m + 5
        for data in words(3):
            b, c, d = g.binary(data)
            rows = list(g.run(g.packet(m, data, "001101"), k + 51))
            for q in (0, 1):
                self.assertEqual(rows[k + 3].replace(1, q).step()[1], d ^ (b & q))
            for change in words(3):
                y = rows[k + 4]
                vals = g.binary(change)
                for i, q in zip((3, 2, 1), vals):
                    y = y.replace(i, q)
                self.assertEqual(y.advance(47).read(50, 3), g.peres(*vals))

    def test_five_bits(self):
        for m, data in product(range(4), words(5)):
            b, c, d, e, f = g.binary(data)
            k = 112 * m + 5
            rows = list(g.run(g.packet(m, data, "101011"), k + 6))
            self.assertEqual(rows[k + 5][1], 1 ^ c ^ d ^ e ^ (m % 2))
            self.assertEqual(rows[k + 6][1], g.five(m, b, c, d, e, f))
            if b or c:
                self.assertNotEqual(rows[k + 4].flip(1).advance(2)[1], rows[k + 6][1])
            if not (m % 2):
                if e == f == 0:
                    self.assertEqual(rows[k + 6][1], (1 - b) & (1 - c) & d)
                if c:
                    self.assertEqual(rows[k + 6][1], f ^ (e & (1 - (d ^ b))))

    def test_recurrence(self):
        for data in words(5):
            m = 2
            r = -(112 * m + 5)
            row = g.packet(m, data, "1101101")
            y = next(g.run(row, 448, r - 8, r + 448))
            a = g.binary(data)
            for j in range(17):
                b, c, d, e, f = a
                self.assertEqual(y.read(r + 28 * j, 6), (1, b, 1 - c, d, e, f))
                if j < 16:
                    y = y.advance(28)
                    a = g.turn(*a)
        for extra in range(5):
            t = 224 << extra
            r = -5
            x = g.packet(0, "00010", "1101101")
            y = next(g.run(x, t, r + t - 5 - extra, r + t)).advance(t)
            self.assertEqual(y.read(r + t, 6 + extra), tuple(x(r - j) for j in range(6 + extra)))

    def test_unbounded_chain(self):
        rng = Random(32)
        m = 1
        k = 112 * m + 5
        tape = "".join(rng.choices("01", k=120))
        x = g.packet(m, "110", tape)
        rows = list(g.run(x, k + 124))
        t = k + 4
        for _ in range(55):
            u = t + g.delay(rows[t])
            source = -(u - 1)
            z = rows[0].flip(source)
            for s in range(t):
                self.assertEqual(z[1], rows[s][1])
                z = z.step()
            self.assertEqual(z[1], rows[t][1])
            self.assertEqual(g.delay(z), g.delay(rows[t]))
            self.assertNotEqual(g.operand(z), g.operand(rows[t]))
            self.assertNotEqual(z.advance(u - t)[1], rows[u][1])
            t = u
        self.assertGreaterEqual(t, k + 59)

    def test_unframed_false_alarm(self):
        rows = list(g.run(g.packet(0, "000"), 16))
        self.assertEqual(g.first_pair(rows), 5)
        self.assertEqual(rows[9][1], 0)
        self.assertTrue(all(rows[t][1] for t in (12, 13, 16)))

    def test_distant_packet(self):
        k, first, second, _ = g.report(100, "011", "01010101")
        self.assertEqual((k, first, second), (11205, (0, 1, 1), (0, 1, 1)))


if __name__ == "__main__":
    unittest.main()
