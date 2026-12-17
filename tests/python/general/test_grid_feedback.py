"""Unedited cone replays and single-cell diagnostics for GridFeedback."""

from itertools import product
from random import Random
import unittest

from research.general.grid_feedback import grid_feedback as gf
from research.general.grid_feedback import grid_feedback_search as gs
from research.general.grid_wire import grid_wire as g


def flip(word, i):
    return word[:i] + str(1 - int(word[i])) + word[i + 1:]


def words(n):
    return map("".join, product("01", repeat=n))


class GridFeedbackTest(unittest.TestCase):
    def test_all_libraries(self):
        self.assertEqual(gf.check_relay(), 4_194_304)
        self.assertEqual(gf.check_chain(), 8192)

    def test_search_independent_of_stored_choices(self):
        self.assertEqual(gs.START, gf.toggles(gf.PARITY, False)[:38])
        for key in range(256):
            code = int(gf.toggles(key)[::-1], 2)
            self.assertEqual(list(gs.batch(code, 0)), [(code, key)])
        hits = list(gs.search(10, 32))
        self.assertEqual((len(hits), len(set(k for _, k in hits))), (14, 13))
        for code, key in hits:
            self.assertEqual(list(gs.batch(code, 0)), [(code, key)])

    def test_physical_neighborhood(self):
        for word in range(128):
            # Seven free sites from -1 through 5. The extra cell on
            # each side is used only for diagnosing the next write.
            x = g.Cone(-3, 7, word << 2)
            y = x.advance(2)
            z = x.flip(1).advance(2)
            u, v = gf.masks(x)
            self.assertEqual(y[1], x[-1] ^ (gf.enabled(x) & (x[1] ^ x[0] ^ 1)))
            self.assertEqual(y[3], x[1] ^ u)
            self.assertEqual(gf.responds(y), (x[1] ^ u) | (x[0] ^ v))
            self.assertEqual(y[1] ^ z[1], gf.enabled(x))
            self.assertNotEqual(y[3], z[3])
            self.assertEqual(y.step()[2] ^ y.flip(2).step()[2], 1 - y[3])
            self.assertEqual(gf.responds(y) ^ gf.responds(z), 1 ^ x[0] ^ v)

    def test_only_five_initial_cells_are_arguments(self):
        for key in (0, 1, 12, 0x96, 0xFF):
            bits = "01101"
            tail = "10001011"
            x = gf.install(key, bits, tail)
            for i in range(5):
                y = gf.install(key, flip(bits, i), tail)
                self.assertEqual([j for j in range(-100, 101) if x(j) != y(j)], [-70 - i])
            z = gf.install(key ^ 0xFF, bits, tail)
            self.assertTrue(all(-69 <= j <= -48 for j in range(-100, 101) if x(j) != z(j)))

    def test_binary_gate_specialization(self):
        for mode in range(16):
            key = sum((((mode >> (s % 4)) & 1) & ((s >> 2) ^ ((s & 3) == 3))) << s
                      for s in range(8))
            for bits in words(5):
                x, y, z, r, v = g.binary(bits)
                a = z ^ (x & y)
                b = mode >> (x + 2 * y) & 1
                row = gf.station(gf.install(key, bits, "111010"), 73)
                self.assertEqual(row[1], a)
                self.assertEqual(row.advance(2)[1], v ^ (a & (r ^ b)))

    def test_arbitrary_turns(self):
        rng = Random(51)
        for n in (0, 1, 3, 16, 120):
            tail = "".join(rng.choices("01", k=2 * n + 32))
            for key, assignment in ((0, 0), (0x6996, 7), (0xFFFF, 15)):
                def at(word):
                    return gf.station(gf.relay(key, assignment, word), 49 + 2 * n)

                x = at(tail)
                y = x.advance(2)
                z = at(flip(tail, 2 * n)).advance(2)
                v = at(flip(tail, 2 * n + 1)).advance(2)
                self.assertEqual(y[3], z[3])
                self.assertNotEqual(y[2], z[2])
                self.assertEqual(gf.responds(y) ^ gf.responds(z), 1 - y[3])
                self.assertNotEqual(y[1], v[1])
                self.assertEqual((y[2], y[3]), (v[2], v[3]))
                table = set()
                for a, b in product("01", repeat=2):
                    state = at(tail[:2*n] + a + b + tail[2*n+2:]).advance(2)
                    table.add((state[1], state[2], state[3]))
                self.assertEqual(table, {(a, b, y[3]) for a, b in product(range(2), repeat=2)})

    def test_mixed_differences(self):
        # The two quadratic interactions cancel in the visible site-2 output.
        rng = Random(53)
        for n in (1, 2, 9, 93):
            for _ in range(6):
                prefix = "".join(rng.choices("01", k=2 * n - 1))
                sides = set()
                table = {}
                for old, q, r in product(range(2), repeat=3):
                    src = gf.relay(0x6996, 7, prefix + f"{old}{q}{r}")
                    x = gf.station(src, 49 + 2 * n)
                    y = x.advance(2)
                    sides.add(tuple(x[i] for i in range(2, 6)))
                    table[x[1], q, r] = y[1], gf.enabled(y), y.step()[2]
                self.assertEqual(len(sides), 1)
                self.assertEqual(len(table), 8)
                for a, b in product(range(2), repeat=2):
                    p, q, t = table[a, b, 0]
                    self.assertEqual(table[a, b, 1], (1 - p, q, 1 - t))
                    self.assertEqual(t, p ^ q)
                for i in range(3):
                    parity = sum(table[a, b, 0][i] for a, b in product(range(2), repeat=2)) % 2
                    self.assertEqual(parity, int(i != 2))

    def test_exact_histograms(self):
        for n, start in ((1, 0), (3, 1), (5, 37), (8, 6)):
            counts = gf.histogram(0x6996, 8, start, n, "1101011" * 13)
            self.assertEqual(sum(counts.values()), 4**n)
            self.assertEqual(counts, {w: 3**w.count("1") for w in words(n)})

    def test_late_comparison(self):
        # All earlier tape cells, including the 22 program toggles,
        # remain the same when we compare the two records.
        rng = Random(127)
        for n in (25, 89):
            for offset in range(1, 5):
                x = "".join(rng.choices("01", k=n))
                i = n - offset
                z = flip(x, i)[:i+1] + "".join(rng.choices("01", k=offset-1))
                results = []
                for suffix in words(offset):
                    switches = "0" * (i + 1) + suffix
                    a = gf.reading(0x96, "01110", x, switches)
                    b = gf.reading(0x96, "01110", z, switches)
                    self.assertEqual(gf.enabled(a), gf.responds(a))
                    self.assertEqual(gf.enabled(b), gf.responds(b))
                    results.append(gf.enabled(a) != gf.enabled(b))
                self.assertTrue(any(results))

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            gf.toggles(256)
        with self.assertRaises(ValueError):
            gf.install(0, "1001")
        with self.assertRaises(ValueError):
            gf.relay(0, 16)
        with self.assertRaises(ValueError):
            gf.reading(0, "00000", "101", "001")


if __name__ == "__main__":
    unittest.main()
