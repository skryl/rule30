"""Test the compact pair clock, ordinary sum and causal two-cell observation."""

from itertools import product
import unittest

from research.track.spool import quotient_pair as pair
from research.track.spool import quotient_pace as pace


class QuotientPair(unittest.TestCase):
    def test_clock(self):
        self.assertEqual(pair.lean(), pair.CHECK.read_text())

    def test_compact_alignment(self):
        for b, d in product(range(2), repeat=2):
            code = pair.compact(b, d)
            self.assertEqual(pace.age(code), 130091)
            self.assertEqual(pace.width(code), 11841351)
            m = (pace.contact(code)-146)//68
            self.assertEqual((725+m) % pair.PERIOD, pair.charge(b, d) % pair.PERIOD)

    def test_sum(self):
        for b, d in product(range(2), repeat=2):
            _, _, bits = pair.trace(b, d)
            self.assertEqual(bits, f"0{b}{d}{b}{b^d}{b^d}{b&d}{b|d}")
            self.assertEqual(int(bits[5:7][::-1], 2), b+d)

    def test_edit(self):
        cases = list(pair.live())
        self.assertEqual(len(cases), 16)
        for b, d, h, g, odd, high in cases:
            _, _, bits = pair.trace(b, d, override=(h, g))
            self.assertEqual(bits[:5]+bits[-1], f"0{b}{d}{b}{odd}{high}")
            self.assertEqual(high + (high and not odd), h+g)


if __name__ == "__main__":
    unittest.main()
