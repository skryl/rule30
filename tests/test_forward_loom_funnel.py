import unittest
from itertools import product

from research.forward_loom.funnel.forward_loom_funnel import (
    CADENCE, Dates, carrier, check, commands, dates, literal,
)


class TestFunnel(unittest.TestCase):
    def test_gate(self):
        check()

    def test_reference(self):
        self.assertEqual(carrier(), (-29, 2))
        self.assertEqual(dates(""), Dates(5846256, 239696816, 754167985, 58462632))

    def test_timing(self):
        for m in range(6):
            seen = set()
            preset = dates("0"*m)
            for word in product("01", repeat=m):
                bits = "".join(word)
                k = len(literal(bits, 1))
                contact, site, delay, trial = dates(bits)
                self.assertEqual((site, delay), (preset.site, preset.latency))
                self.assertEqual(contact+delay, 25+13*trial)
                self.assertNotIn(contact, seen)
                seen.add(contact)
                for v in range(2):
                    c = list(commands(bits, v, k+1))
                    self.assertTrue(all(t % CADENCE == 0 for _, t, _ in c))
                    self.assertTrue(all("11" not in w and t < contact for _, t, w in c[:k+1]))
                    if v:
                        self.assertEqual(c[k][2], "1")
                        self.assertEqual(c[k+1], (k+1, contact, "11"))
                    else:
                        self.assertEqual(len(c), k+1)
                        self.assertEqual(c[-1][2], "")

    def test_growth(self):
        x = "10110100010"
        start = 4*len(x)+3
        states = list(commands(x, 1, start+4*80))
        for k in range(81):
            self.assertEqual(states[start+4*k][2], "1"*(k+2))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            literal("0102", 1)
        with self.assertRaises(ValueError):
            literal("11", 3)


if __name__ == "__main__":
    unittest.main()
