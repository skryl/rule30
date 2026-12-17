from itertools import product
import unittest

from research.general.append import recurrent_append as ra


class AppendTests(unittest.TestCase):
    def test_encoder(self):
        for word in ("", "0", "1_", "1_0011"):
            for choices in product("01", repeat=len(word)+1):
                g = 0
                program = ra.encode(word, "".join(choices))
                for symbol, item in zip(word+"|", program):
                    a, b, c = map(int, item)
                    self.assertEqual(ra.decode((a ^ g ^ c, b ^ g ^ c)), symbol)
                    g ^= a ^ c
                self.assertEqual(g, 1)

    def test_after_marker(self):
        program = ra.encode("1", "10")
        row = ra.seed(program, 1, 1)
        old = "".join(ra.decode(x.second) for x in ra.replay(row, len(program)))
        new = "".join(ra.decode(x.second) for x in ra.allocations(row, len(program), 6))
        self.assertEqual(old+new, "1|0_0_0_")

    def test_contacts(self):
        for a in (0, 1):
            row = ra.seed((), a, 1)
            for edit in [None] + list(product(range(3), ra.EDITS)):
                g = 1-a
                for x in ra.allocations(row, 0, 5, edit):
                    i = x.i
                    g ^= edit == (i, "selector")
                    self.assertEqual(x.loaded, (1, i % 2))
                    self.assertEqual(x.gate, g)
                    low = g ^ (edit == (i, "first-low"))
                    high = g ^ (i % 2) ^ (edit == (i, "first-high"))
                    self.assertEqual(x.first, (low, high))
                    g = low ^ 1 ^ (edit == (i, "low"))
                    self.assertEqual(x.second, (g, high ^ (edit == (i, "high"))))
                    self.assertEqual(x.receiver, g)


if __name__ == "__main__":
    unittest.main()
