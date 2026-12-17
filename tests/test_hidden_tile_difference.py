import unittest

from research.hidden_tile.difference import hidden_tile_difference as diff
from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, PIN
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, words


class DifferenceTest(unittest.TestCase):
    def test_stripe(self):
        for ticks in (0, 1, 2, 3, 15, 16, 17, 18, 68, 120, 1258):
            self.assertEqual(diff.calibration(ticks), diff._python_pin(ticks))
        self.assertEqual(diff.calibration(0), "10000010")

    def test_terminal_segments(self):
        self.assertEqual(len(diff.END), 1362)
        x = Row("", 0, diff.END[::-1], diff.END)
        back = list(x.cone(17, 16 + len(diff.END), 17))[-1]
        self.assertEqual(back, tuple(map(int, diff.END)))

    def test_independent_scalar_cones(self):
        for k in (0, 1):
            row = diff.install("", k)
            horizon = diff.stop(0, k) + 48
            _, actual = sample(row, [(t, -11, 9) for t in range(horizon + 1)])
            scalar = ["".join(map(str, bits)) for bits in row.cone(-11, -3, horizon)]
            self.assertEqual(actual, scalar)
            hits = tuple(t for t, bits in enumerate(actual) if bits == diff.MARKER)
            self.assertEqual(hits, (1224, 1329) if k else ())
            if not k:
                self.assertTrue(all(s[:8] == "01010101" for s in scalar[1268:]))

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_tie_cancels_late_hit(self):
        for w, first in [("00", 15504), ("01", None), ("10", None), ("11", 16880)]:
            _, result = diff.replay(w, 1, extra=256)
            self.assertEqual(result.first, first)
            self.assertEqual(result.stop, 16864)
            self.assertEqual(bool(result.hits), first is not None)
        _, result = diff.replay("10", 1, extra=256, backend="python")
        self.assertEqual(result.hits, ())

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_two_local_copies(self):
        for w in words(2):
            row = diff.nonzero(w)
            self.assertEqual(row, diff.install(diff.twice(w), len(w)))
            self.assertEqual((row.left, row.right), ("01", WORDS[0]))
            east = 90 + 2280 * len(w)
            self.assertEqual(row.start + len(row.data), east + 234)
            for i, b in enumerate(w):
                j = east - 16560 * (i + 1) - row.start
                self.assertEqual(row.data[j:j + 16560], BLOCKS[int(b)] * 2)
                other = str(1 - int(b))
                updated = row.data[:j] + BLOCKS[int(other)] * 2 + row.data[j + 16560:]
                self.assertEqual(diff.nonzero(w[:i] + other + w[i + 1:]),
                                 Row(updated, row.start, row.left, row.right))
            _, r = diff.replay(w)
            self.assertEqual(bool(r.hits), w.count("0") != w.count("1"))

    def test_invalid_parameters(self):
        with self.assertRaises(ValueError):
            diff.nonzero("0X")
        with self.assertRaises(ValueError):
            diff.install("0", -1)
        with self.assertRaises(ValueError):
            diff.replay("", extra=-1)
        with self.assertRaises(ValueError):
            diff.calibration(-1)
