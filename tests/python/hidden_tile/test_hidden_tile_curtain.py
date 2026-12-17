import unittest

from research.hidden_tile.curtain import hidden_tile_curtain as curtain
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, MIDDLE, PIN, SHORT
from research.general.rule30.rule30 import words


class CurtainTest(unittest.TestCase):
    def test_offsets(self):
        w = curtain.MARKER
        self.assertEqual(len(w), 171)
        x = int(w[::-1], 2)
        for d in range(1, 78):
            x ^= ((x >> 1) | (x >> 2))
            length = 93 - d
            observed = f"{x:0171b}"[::-1][78 - d:78 - d + length]
            self.assertNotEqual(observed, w[78:78 + length])

    def test_connectors(self):
        for p in range(17):
            a, b = (curtain._east(piece, p) for piece in (SHORT, MIDDLE))
            self.assertEqual(a[:6], b[:6])
            self.assertNotEqual(a[6], b[6])

    def test_inverse_warning(self):
        # Put the marker into an artificial one-tick prehistory with a
        # known eastern stripe. Reconstruct it from its forward image.
        top = 12
        x = int((curtain.MARKER + curtain._stripe(1, top + 2))[::-1], 2)
        y = x ^ ((x >> 1) | (x >> 2))
        digits = f"{y:0{top+169}b}"[-(top + 169):]
        history, mask = curtain._history(top)
        self.assertFalse(curtain._extend(history, mask, top, top - 1, digits[:-1]))
        self.assertTrue(curtain._extend(history.copy(), mask, top, -169, digits[-1:]))
        other = str(1 - int(digits[-1]))
        self.assertFalse(curtain._extend(history, mask, top, -169, other))

    def test_lengths(self):
        for n in (0, 1, 2, 5, 7):
            self.assertEqual(len(curtain.padding(n)), 132 * curtain.budget(n))
        for w in words(10):
            q = curtain.signed(["", w, ""])
            self.assertEqual(any(x.count("1") < k for x, k in q),
                             2 * w.count("1") != len(w))

    def test_empty(self):
        _, r = curtain.replay([])
        self.assertEqual(r.patch_size, 17)
        self.assertIsNone(r.first)

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_replacement(self):
        a = curtain.install([("00", 1)])
        b = curtain.install([("10", 1)])
        dock = curtain.size(2) - 37 - 132 * curtain.budget(2)
        p = dock - 8280 - a.start
        self.assertEqual(a.start, b.start)
        self.assertEqual(a.data[p:p+8280], BLOCKS[0])
        self.assertEqual(b.data, a.data[:p] + BLOCKS[1] + a.data[p+8280:])

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_tie_and_overshoot(self):
        for w, hit, handoffs in (("01", None, (46015, 73580)), ("11", 73283, (46015,))):
            _, r = curtain.replay(curtain.signed([w]))
            self.assertEqual((r.first, r.restarts), (hit, handoffs))
            self.assertLessEqual(r.patch_size, 519 + 220000 * len(w))

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_longer_continuation(self):
        _, r = curtain.replay([("0101", 2), ("00001", 2)])
        self.assertEqual(r.restarts, (92243,))
        self.assertEqual(r.first, 154089)

    def test_invalid(self):
        for q in ([("01", -1)], [("x", 0)], [("011", 0.5)]):
            with self.assertRaises(ValueError):
                curtain.install(q)
        with self.assertRaises(ValueError):
            curtain.replay([], extra=-1)
