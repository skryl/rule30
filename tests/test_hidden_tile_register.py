from itertools import product
import unittest

from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, PIN
from research.hidden_tile.register.hidden_tile_register import install, replay


class RegisterTest(unittest.TestCase):
    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_controls(self):
        for a, b, c, d in product(range(2), repeat=4):
            with self.subTest(a=a, b=b, c=c, d=d):
                _, r = replay(str(a), controls=f"{b}{c}{d}")
                self.assertEqual((r.write, r.generated, r.stored), (16330, a, a ^ b))
                self.assertEqual(r.reports, (16331,) * (d ^ (c | (a ^ b))))
                self.assertEqual(r.flip_generated, bool(d ^ (c | (1 ^ a ^ b))))
                self.assertEqual(r.flip_stored, r.flip_generated)

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_majority(self):
        _, low = replay("001", 2, "100")
        _, high = replay("101", 2, "100")
        self.assertEqual(low.reports, (39825,))
        self.assertEqual(high.reports, ())
        self.assertFalse(low.flip_generated)
        self.assertTrue(high.flip_generated)

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_separation(self):
        a, b, c = install("0"), install("1"), install("1", controls="111")
        cut = -16330 - a.start
        slot = cut + 157 + 1326
        self.assertEqual(a.data[:slot], b.data[:slot])
        self.assertEqual(a.data[slot:slot + 8280], BLOCKS[0])
        self.assertEqual(b.data[slot:slot + 8280], BLOCKS[1])
        self.assertEqual(a.data[slot + 8280:], b.data[slot + 8280:])
        self.assertNotEqual(b.data[:cut], c.data[:cut])
        self.assertEqual(b.data[cut:], c.data[cut:])

    def test_invalid(self):
        for args in [("", -1), ("a",), ("", 1, "00")]:
            with self.assertRaises(ValueError):
                install(*args)
