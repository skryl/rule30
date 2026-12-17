import unittest

from research.track_quorum.overview.track_quorum import rows
from research.track_quorum.dfa.track_quorum_dfa import (
    edges, escapes, exhaustive, masks, representatives, trees, viable,
)


class WaitingStateTests(unittest.TestCase):
    def test_counts(self):
        expected = [(1, 1), (2, 2), (6, 4), (24, 9), (120, 20), (720, 48)]
        for n, counts in enumerate(expected, 1):
            self.assertEqual((len(list(trees(n))), len(list(representatives(n)))), counts)

    def test_every_lane(self):
        for n in range(1, 4):
            m = masks(n)
            for p in trees(n):
                for w in ([], [0], [1], [1, 0, 0], [1, 1, 0, 1, 0, 0]):
                    _, v = viable(w, p, m)
                    for k in range((2 * n)**n):
                        table = edges(p, k)
                        for i in range(1, n + 1):
                            self.assertEqual(bool((v[i] >> k) & 1), not escapes(w, table, i))

    def test_five(self):
        w = list(rows(0, 1, 584))[412:]
        self.assertEqual(len(w), 172)
        self.assertEqual(int("".join(map(str, w)), 2),
                         0x4d470f77edc1910b58c5997139d5b20c6af0d29db54)
        result, witness = exhaustive(w)
        self.assertIsNone(witness)
        self.assertEqual((len(result), max(result.values())), (20, 172))
        for shorter in (w[1:], w[:-1]):
            _, witness = exhaustive(shorter)
            self.assertIsNotNone(witness)
            self.assertFalse(escapes(shorter, *witness))

    def test_relabeling(self):
        for w in ([0] * 90, list(rows(0, 1, 120))):
            d, v = exhaustive(w, 4)
            e, u = exhaustive(w, 4, quotient=False)
            self.assertEqual(v is None, u is None)
            if v is None:
                self.assertEqual(max(d.values()), max(e.values()))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            exhaustive([0, 1, 2])
        with self.assertRaises(ValueError):
            exhaustive([1, 0], 0)


if __name__ == "__main__":
    unittest.main()
