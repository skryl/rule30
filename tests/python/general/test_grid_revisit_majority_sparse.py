import unittest

from research.general.grid_revisit import grid_revisit_majority_sparse as s
from research.general.orbits.orbits import sample


class SparseTest(unittest.TestCase):
    def test_bare_words(self):
        for n in range(16):
            bits = f"{n:04b}"
            row, ts = s.prepare(bits)
            self.assertEqual(ts, [0, 1, 5, 1029])
            self.assertEqual("".join(str(row[2*t]) for t in ts), bits)
            self.assertEqual(row.data.count("1"), bits.count("1"))
            _, reports = s.replay(bits)
            active = 0
            for (time, a), b, t in zip(reports, bits, ts, strict=True):
                active ^= int(b)
                self.assertEqual((time, a), (t, str(active)))

    def test_independent_pairs(self):
        for n in range(64):
            x, y = f"{n >> 3:03b}", f"{n % 8:03b}"
            row, ts = s.prepare(x, y)
            self.assertEqual(ts, [0, 2, 34])
            self.assertEqual("".join(str(row[2*t]) for t in ts), x)
            self.assertEqual("".join(str(row[2*t+1]) for t in ts), y)
            _, values = s.replay(x, y, backend="python")
            self.assertEqual([a for _, a in values], s.model(x, y))
            if y == "000":
                for k, (_, a) in enumerate(values):
                    self.assertEqual(int(a[0]), x[:k+1].count("1") % 2)
                    self.assertEqual("1" in a, "1" in x[:k+1])

    def test_causal_and_restored(self):
        seed, ticks = s.prepare("101", reserve="10")
        self.assertEqual(ticks, [0, 4, 1028])
        requests = [(t, t-2, 3) for t in ticks]
        self.assertEqual(sample(seed, requests)[1], ["101", "101", "100"])
        self.assertEqual(sample(seed, requests, flip=(4, 4))[1], ["101", "101", "101"])
        for k in range(3):
            reports = s.replay("1011", flip_at=k)[1]
            self.assertEqual([int(y) for t, y in reports],
                             [x ^ int(j > k) for j, x in enumerate([1, 1, 0, 1])])

    def test_first_receiver(self):
        for a in "01":
            self.assertEqual(s.station(a)[1], 1-int(a))
            for b in "01":
                self.assertEqual(s.station(a, b, backend="python")[1], int(a) | int(b))

    def test_guard(self):
        for args in [("",), ("10000",), ("1111", "1111"), ("01", "1"), ("1a",)]:
            with self.assertRaises(ValueError):
                s.prepare(*args)


if __name__ == "__main__":
    unittest.main()
