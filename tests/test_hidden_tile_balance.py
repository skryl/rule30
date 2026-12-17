import unittest

from research.hidden_tile.balance import hidden_tile_balance as balance
from research.hidden_tile.overview.hidden_tile import WORDS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, words


class HiddenTileBalanceTest(unittest.TestCase):
    def test_timing_stripe_reference(self):
        for ticks in (0, 1, 16, 17, 68, 256, 511, 1224):
            self.assertEqual(balance.calibration(ticks), balance._python_pin(ticks))

    def test_clock_and_fixed_blocks(self):
        a, b = balance.BLOCKS
        self.assertEqual((len(a), len(b)), (8280, 8280))
        self.assertNotEqual(a, b)
        # Two mixed packets evolve on an actual periodic row.
        x = Row("", 0, (a + b)[::-1], a + b)
        back = list(x.cone(17, 16 + len(a + b), 17))[-1]
        self.assertEqual(back, tuple(map(int, a + b)))
        self.assertEqual([i for i, (x, y) in enumerate(zip(balance.HEADER, WORDS[0] * 9))
                          if x != y], [89])

    def test_ordered_pairs(self):
        for w in words(6):
            p = balance.pairs(w)
            self.assertEqual(len(p), len(w) ** 2)
            self.assertEqual(p.count("1"), 2 * w.count("0") * w.count("1"))
            self.assertEqual(2 * p.count("1") < len(p), w.count("0") != w.count("1"))

    def test_exact_cone(self):
        # An independent unpacked simulator, including the acceptance tick.
        for k in (0, 1):
            x = balance.install("", k)
            horizon = balance.cutoff(0, k) + 32
            _, packed = sample(x, [(t, -12, 13) for t in range(horizon + 1)])
            scalar = ["".join(map(str, bits)) for bits in x.cone(-12, 0, horizon)]
            self.assertEqual(packed, scalar)
            self.assertEqual([t for t, bits in enumerate(scalar) if bits == balance.MARKER],
                             [1224] if k else [])

    def test_one_packet(self):
        for w in ("0", "1"):
            _, r = balance.replay(w, backend="python")
            self.assertEqual(r.hits, (8364,) if w == "0" else ())

    @unittest.skipUnless(balance.PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_replace_one_packet(self):
        w = "001"
        x = balance.install(w)
        self.assertEqual((x.left, x.right), ("10", WORDS[0]))
        end = 90 + 1140 * len(w)
        self.assertEqual(x.start + len(x.data), end + 234)
        for i, b in enumerate(w):
            a = end - 8280 * (i + 1) - x.start
            self.assertEqual(x.data[a:a + 8280], balance.BLOCKS[int(b)])
            y = balance.install(w[:i] + str(1 - int(b)) + w[i + 1:])
            self.assertEqual(y, Row(x.data[:a] + balance.BLOCKS[1 - int(b)] + x.data[a + 8280:],
                                    x.start, x.left, x.right))

    @unittest.skipUnless(balance.PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_accept_reject_and_unequal(self):
        for w in words(2):
            self.assertEqual(balance.nonzero(w), balance.install(balance.pairs(w)))
            _, r = balance.replay(w, unequal=True)
            self.assertEqual(bool(r.hits), w.count("0") != w.count("1"))
            if r.hits:
                self.assertEqual(r.guaranteed, r.hits[0])
        for k in (0, 1, 2, 3):
            _, r = balance.replay("01", k)
            self.assertEqual(bool(r.hits), 1 < k)

    @unittest.skipUnless(balance.PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_rearming_at_each_prefix(self):
        word = "001"
        row = balance.install(word)
        data = "".join(balance.BLOCKS[int(b)] for b in word[::-1])
        for i in range(len(word) + 1):
            tick = 68 + 7140 * i + 170 * word[:i].count("1")
            ray = 90 + 1140 * len(word) - 8280 * i
            unused = data[:8280 * (len(word) - i)]
            windows = [(t, ray + t, 1) for t in range(tick + 10)]
            windows.insert(tick, (tick, ray + tick - len(unused), len(unused) + 13))
            _, observed = sample(row, windows)
            self.assertEqual(observed.pop(tick), unused + balance.MARKER)
            first = next(t for t, b in enumerate(observed) if int(b) != balance.CLOCK[t % 17] & 1)
            self.assertEqual(first, tick + 9)

    def test_invalid_parameters(self):
        for f in (balance.install, balance.nonzero, balance.pairs):
            with self.assertRaises(ValueError):
                f("0a1")
        with self.assertRaises(ValueError):
            balance.install("010", -1)
        with self.assertRaises(ValueError):
            balance.replay("", extra=-1)
        with self.assertRaises(ValueError):
            balance.replay("", 1, unequal=True)
