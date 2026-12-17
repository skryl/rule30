import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track_quorum.overview.track_quorum import REFERENCE, SPAN, region, rows, scan


class TestQuorum(unittest.TestCase):
    def test_reference(self):
        self.assertEqual(REFERENCE, 1 + 2 * 0x4924924D2)
        self.assertEqual(REFERENCE.bit_length(), 36)
        self.assertTrue(region(0, 1, SPAN-1))
        self.assertFalse(region(0, 1, SPAN))
        self.assertTrue(region(-4*SPAN-1, 1, 1))
        self.assertFalse(region(-4*SPAN-1, 1, 2))
        self.assertEqual(list(rows(-4*SPAN-1, 1, 1)), [0])
        self.assertEqual(list(rows(SPAN-2, 1, 1)), [0])
        with self.assertRaises(ValueError):
            next(rows(SPAN-2, 2, 1))

    def test_scalar(self):
        seed = Row(bin(REFERENCE)[2:][::-1])
        for s in (-119, -3, 0, 31, 59):
            _, raw = sample(seed, [(t+1, s+1, 17) for t in range(130)], "python")
            self.assertEqual(list(rows(s, 17, 130)), [int(bits[::-1], 2) for bits in raw])

    def test_history(self):
        width, steps, cutoff = 5, 80, 12
        found = scan([-7, 0, 33], width, steps, cutoff)
        for site, record in found.items():
            values = list(rows(site, width, steps))
            across, down = {}, {}
            for j in range(cutoff, steps):
                across.setdefault(values[j], j)
                if j + width <= steps:
                    word = "".join(str(n & 1) for n in values[j:j+width])
                    down.setdefault(int(word, 2), j+width-1)
            self.assertEqual((record.across, record.down), (across, down))
        self.assertFalse(scan([0], 4, 10, 7)[0].down)
        for args in [([], 1, 1), ([0], 0, 1), ([0], 2, 2, 2), ([0], 2, 2, -1)]:
            with self.assertRaises(ValueError):
                scan(*args)

    def test_coverage(self):
        expected = {-26: (8479, 8664), -3: (6072, 8811), 0: (8059, 11384),
                    1: (8790, 8570), 32: (9507, 7755)}
        found = scan(expected)
        for site, dates in expected.items():
            record = found[site]
            self.assertEqual((len(record.across), len(record.down)), (1024, 1024))
            self.assertEqual((max(record.across.values()), max(record.down.values())), dates)
        last = max(found[0].down, key=found[0].down.get)
        self.assertNotIn(last, scan(steps=11384)[0].down)


if __name__ == "__main__":
    unittest.main()
