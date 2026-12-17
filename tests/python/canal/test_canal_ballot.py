import unittest

from research.canal.ballot.canal_ballot import defects, history, install, replay


class Ballot(unittest.TestCase):
    def test_sharp(self):
        for bits, end in (("110", 4), ("101", 3), ("011", 5), ("111", 4)):
            self.assertEqual(len(history(bits)), end+1)
            for t in range(end+1):
                r = replay(bits, t)
                self.assertEqual((r.first, r.western), (156+t, 285+t))
            with self.assertRaises(ValueError):
                install(bits, end+1)
        self.assertEqual(defects("011", 5), (9, 13, 15, 17, 23, 25, 28, 29, 30, 34, 36))
        self.assertEqual(replay("011", 5, backend="python"), replay("011", 5))

    def test_negative(self):
        for bits in ("000", "100", "010", "001"):
            for t in range(min(6, len(history(bits)))):
                self.assertIsNone(replay(bits, t).first)

    def test_single(self):
        self.assertEqual(defects("011", 1), (29, 40))
        self.assertEqual(defects("010", 1), (29,))
        self.assertEqual(replay("011", 1).first, 157)
        self.assertIsNone(replay("010", 1).first)
        positive = [history(w) for w in ("110", "101", "011", "111")]
        negative = [history(w) for w in ("000", "100", "010", "001")]
        for x in positive:
            for y in negative:
                for u, v in zip(x[2:], y[2:]):
                    self.assertGreaterEqual((u ^ v).bit_count(), 2)

    def test_domain(self):
        for bits, delay in (("", 0), ("10", 0), ("1000", 1), ("011", -1), ("010", 6)):
            with self.assertRaises(ValueError):
                install(bits, delay)


if __name__ == "__main__":
    unittest.main()
