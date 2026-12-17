import itertools
import unittest

from research.forward_loom_bobbin.twin.forward_loom_bobbin_twin import B, P, X, Y, Z, cursor, delayed, replay, seed


def words(k):
    return map("".join, itertools.product("01", repeat=k))


class TwinTests(unittest.TestCase):
    def test_literal_pair(self):
        self.assertEqual(seed("01"), X+Y+Y+X+"0000")
        rows = list(replay("01", 2))
        self.assertEqual([row.tape for row in rows[:3]],
                         [Y+X+X+Y, Y+P+P+Y, Y+Z+Z+Y])
        self.assertEqual(rows[2].choices, ((67, "0", ""), (77, "1", X)))
        self.assertEqual(rows[3].tape, Y+Y+X+Y+X+Y)

    def test_all_words(self):
        for n in range(6):
            for w in words(n):
                for m, j, start, tape, choices in replay(w, 4):
                    self.assertEqual(len(tape), 5*n*(m+2))
                    self.assertEqual(start % 5, 4)
                    self.assertEqual("".join(b for _, b, _ in choices), w)
                    for i, (k, _, _) in enumerate(choices):
                        self.assertEqual(k, cursor(n, m, j, i))
                        self.assertEqual(k % 5, (0, 4, 2)[j])

    def test_independence(self):
        left = list(replay("01011", 8))
        right = list(replay("01111", 8))
        for a, b in zip(left, right, strict=True):
            self.assertEqual(a.start, b.start)
            self.assertEqual([i for i in range(5) if a.choices[i] != b.choices[i]], [2])
            self.assertEqual(a.choices[2][0], b.choices[2][0])

    def test_delayed_data(self):
        for k in range(1, 4):
            for w in words(3):
                t, tape, choices = delayed(w, k)
                self.assertEqual(t % 5, 0)
                self.assertEqual(tape, "".join(P if b == "0" else B+"00000" for b in w))
                self.assertEqual([high for _, high, _ in choices],
                                 ["1" if b == "0" else "0" for b in w])

    def test_range(self):
        for args in ((0, 0, 0, 0), (1, -1, 0, 0), (1, 1, 3, 0), (1, 0, 0, 1)):
            with self.assertRaises(ValueError):
                cursor(*args)
        with self.assertRaises(ValueError):
            delayed("0", 0)
        with self.assertRaises(ValueError):
            list(replay("02", 1))
        with self.assertRaises(ValueError):
            list(replay("10", -1))


if __name__ == "__main__":
    unittest.main()
