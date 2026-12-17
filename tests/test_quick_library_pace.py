import unittest
from itertools import product

from research.quick_library.pace import quick_library_pace as pace
from research.quick_library.braid.quick_library_braid import PAIRS


class Pace(unittest.TestCase):
    def test_every_extension(self):
        self.assertEqual(pace.validate(), (2418, 23))

    def test_only_literal_sites(self):
        args = (False, ["00"]*3, 2)
        start, base = pace.layout(*args)
        top = start + len(base) - 32

        def changes(address, pairs):
            site, data = pace.layout(address, pairs, 2)
            self.assertEqual((site, len(data)), (start, len(base)))
            return [site+i for i, (x, y) in enumerate(zip(data, base)) if x != y]

        self.assertEqual(changes(True, args[1]), [top+20])
        for k in range(3):
            for pair, offset in (("10", 79), ("01", 11)):
                records = ["00"]*3
                records[k] = pair
                self.assertEqual(changes(False, records), [top-1264*k-offset])

    def test_every_short_tape(self):
        for n in range(3):
            for pairs in product(PAIRS, repeat=n):
                for a, c in product(range(2), range(n+1)):
                    h = pace.score(a, pairs)
                    want = 3648*n+419+180*c-240*h if h >= c else None
                    self.assertEqual(pace.first(a, pairs, c), want, (a, pairs, c))

    def test_stationary_gate(self):
        pairs = ["10", "01"]
        self.assertEqual(pace.replay(0, pairs, 1)[1], 7415)
        self.assertIsNone(pace.replay(1, pairs, 1)[1])
        self.assertEqual(pace.replay(0, ["10", "10"], 1)[1], 7655)
        self.assertEqual(pace.replay(0, [], 0, backend="python")[1], 419)

    def test_running_parity(self):
        for word in ("10101", "10000", "00010"):
            pairs = ["10" if b == "1" else "01" for b in word]
            high = sum(word[:i].count("1") % 2 for i in range(1, len(word)+1))
            self.assertEqual(pace.score(0, pairs), high)
            self.assertEqual(pace.first(0, pairs, 3) is not None, high >= 3)

    def test_bad_arguments(self):
        for args in ((2, [], 0), (0, [], 1), (0, [], -1), (1, ["2"], 1)):
            with self.assertRaises(ValueError):
                pace.layout(*args)
        with self.assertRaises(ValueError):
            pace.replay(0, [], 0, extra=-1)


if __name__ == "__main__":
    unittest.main()
