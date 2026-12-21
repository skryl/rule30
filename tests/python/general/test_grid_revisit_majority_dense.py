import itertools
import unittest

from research.general.grid_revisit import grid_revisit_majority_dense as d
from research.general.orbits.orbits import sample


class DenseTest(unittest.TestCase):
    def test_dates(self):
        dates = d.dates()
        self.assertEqual(len(set(dates)), 512)
        self.assertEqual(max(dates), d.LAST)
        self.assertEqual(dates[:4], (0, 329, 1016, 219))
        for word in (0, 1, 3, 15, 39, 231, 253, 511, dates.index(d.LAST)):
            self.assertEqual(d.seed(word).data[:9][::-1], f"{word:09b}")
            self.assertEqual(d.test_word(word, word)[2], "00000")
            self.assertNotEqual(d.test_word(word ^ 1, word)[2], "00000")
        self.assertEqual(d.test_word(137, 137, cycle=1, backend="python")[2], "00000")

    def test_turns(self):
        for word in (0, 1, 16, 85, 245, 384, 511):
            _, v = d.orbit(word)
            self.assertEqual(v[-1], word)
            for x, y in zip(v, v[1:]):
                f, g, a, b = (x >> i & 1 for i in range(5, 9))
                expected = 1 ^ f ^ (b & (1-g))
                self.assertEqual(y >> 5 & 1, expected)
                self.assertEqual(y >> 6 & 1, 1 ^ g ^ a)
                self.assertEqual(y >> 7, (x >> 7) ^ 3)
            altered = d.orbit(word, 2, rewrite=True)[1][2]
            self.assertEqual((v[2] ^ altered) >> 5 & 1, int(word < 256))
        self.assertEqual(len(set(d.orbit(16)[1])), 32)

    def test_route(self):
        for a, b, first, second in itertools.product((0, 1), repeat=4):
            suffix = "1001011000"
            _, result = d.release(a, b, suffix, first=first, second=second)
            self.assertEqual(result.first, a)
            self.assertEqual(result.second, int(not (b or (a ^ first))))
            self.assertEqual(result.trit, 1 ^ result.second ^ second)
            self.assertEqual(result.marker, result.second ^ second)
            self.assertEqual(result.suffix, suffix)
        self.assertEqual(d.release(0, 0, "", backend="python")[1].marker, 1)

    def test_further_operands(self):
        for a, b, first, second in [(0, 0, 0, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 0, 1, 0)]:
            word = "1101"
            _, result = d.cascade(a, b, word, first=first, second=second)
            expected = str(int(not (b or (a ^ first))) ^ second)
            for digit in word:
                expected += "0" if expected[-1] == digit == "1" else "1"
            self.assertEqual(result, expected)

    def test_shared_row_and_continuation(self):
        rows = [d.plate(a, b) for a, b in itertools.product((0, 1), repeat=2)]
        self.assertEqual([k for k in range(-522, 1) if len({s[k] for s in rows}) > 1],
                         [-22, -21])
        for r in rows:
            waits = [(0, -29, 30), (4096, 4096-29, 30)]
            u, v = sample(r, waits)[1]
            self.assertEqual(u, v)
            word = 85+128*r[-22]+256*r[-21]
            self.assertEqual(u, d.seed(word).data)
        prior = [(t, t-385, 2) for t in range(528)]
        for r in rows:
            pairs = sample(r, prior)[1]
            self.assertEqual("".join(str(min(int(z, 2), 2)) for z in pairs), d.BEFORE)


if __name__ == "__main__":
    unittest.main()
