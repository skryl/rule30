import unittest

from research.flare.first.flare_first import bit
from research.flare.tidepool.flare_tidepool import WEST
from research.general.orbits.orbits import sample
from research.queue_veto.distinct.queue_veto_distinct import BITS, DATE, DUE, EDITS, OFFSET, PORT, READS, START
from research.queue_veto.distinct.queue_veto_distinct import data, payload, stationary
from research.general.rule30.rule30 import Row


def frame(z, n):
    for _ in range(n):
        z ^= (z >> 1) | (z >> 2)
    return z


class Distinct(unittest.TestCase):
    def test_input_separation(self):
        self.assertEqual([data(a, b) for a, b in BITS], [8115, 7863, 4915, 4663])
        for a, b in BITS:
            z = data(a, b)
            self.assertEqual(z ^ data(a ^ 1, b), sum(1 << k for k in (7, 10, 11)))
            self.assertEqual(z ^ data(a, b ^ 1), sum(1 << k for k in (2, 8)))

    def test_address_ranks(self):
        for a, b in BITS:
            z = frame(data(a, b), 7)
            self.assertEqual([(z >> d) & 1 for d in OFFSET], [a, 1-a, b, 1-b, a, b, 1])
            for j, d in enumerate(OFFSET):
                self.assertEqual((frame(z, 1 << j) ^ z).bit_length(), d+1)

    def test_geometry(self):
        self.assertEqual((DATE, PORT, START, DUE), (11723, 375403, 375417, 762526))
        self.assertEqual(READS, ((519, 375941), (1826, 376133), (1927, 377347)))

    def test_three_edits(self):
        left = "".join(str(bit(134-i)) for i in range(143))
        reads = [(t, site-PORT+6) for t, site in READS]
        for a, b in BITS:
            x = Row(WEST+payload(a, b), 0, left)
            for i, k, j in EDITS:
                edits = [r for r, active in zip(reads, (i, k, j)) if active]
                expected = int(not ((a ^ i ^ k) or (b ^ j)))
                self.assertEqual(stationary(a, b, i, k, j), expected)
                _, got = sample(x, [(*r, 1) for r in reads]+[(DATE, 6, 1)], flips=edits)
                self.assertEqual(got, [str(a), str(a ^ i), str(b), str(expected)])


if __name__ == "__main__":
    unittest.main()
