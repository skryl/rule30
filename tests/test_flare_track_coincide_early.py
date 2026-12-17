from itertools import product
from random import Random
import unittest

from research.flare.track_coincide_early.flare_track_coincide_early import fields, patch, run


class Early(unittest.TestCase):
    def test_independent(self):
        z = patch("000000000")
        self.assertEqual(z ^ patch("001000000"), 1 << 16)
        self.assertEqual(z ^ patch("000000100"), 1 << 14)
        self.assertEqual(z ^ patch("001000100"), (1 << 14) | (1 << 16))
        for bad in ("", "0"*8, "1"*9, "000a00000", "0"*27):
            with self.assertRaises(ValueError):
                fields(bad)

    def test_deliveries(self):
        for backend, shift in (("auto", 1), ("python", 0)):
            for a, b in product("01", repeat=2):
                r = run(f"00{a}000{b}00", 32, shift, backend=backend)
                if (a, b) == ("0", "0"):
                    self.assertEqual((r.startup, r.tests), ("1116", "7"))
                    self.assertEqual((r.empty, r.first_00_end), (360, 292+286*shift))
                else:
                    self.assertIsNone(r.empty)
                    self.assertIsNone(r.first_00_end)
                    self.assertEqual(r.startup, "1100")
                    self.assertEqual(r.tests, "00002"+"0"*27 if a == "0" else "0"*32)

    def test_all_nine(self):
        for rest in product("01", repeat=6):
            w = list("0"*9)
            for i, b in zip((1, 2, 3, 5, 6, 7), rest):
                w[i] = b
            r = run("".join(w), 10)
            self.assertEqual(r.empty is not None, w[2] == w[6] == "0")

    def test_padding(self):
        rng = Random(19)
        for k in range(1, 7):
            q = 1 << k
            for a, b in product("01", repeat=2):
                w = [rng.choice("01") for _ in range(9*q)]
                w[::2*q] = f"0{a}0{b}0"
                r = run("".join(w), 64)
                self.assertEqual(r.patch, hex(patch(f"00{a}000{b}00")))
                self.assertEqual(r.first_request, 360*q-30)
                self.assertEqual(r.empty, 360*q if a == b == "0" else None)
