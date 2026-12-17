"""Exact local witnesses and the monotone late-reader calendar."""

import itertools
import unittest

from research.penta_toll_east.strike_grid_needle.penta_toll_east_strike_grid_needle import (
    MARK, acquire, advance, forbidden, raw_witness, ray, site, visit, wave, witness,
)


class Needle(unittest.TestCase):
    def test_contact(self):
        self.assertEqual(forbidden(), {"00100", "11011"})
        self.assertEqual(witness(), MARK)
        self.assertEqual(raw_witness(), MARK)

    def test_speed(self):
        for q in range(280):
            for t in range(max(0, (1 << q)-12), (1 << q)+13):
                self.assertIn(site(t+1)-site(t), (0, 1, 2))
        for k in range(12):
            q = 8*(1 << k)+1
            self.assertEqual([ray((1 << q)+i) for i in range(1, 11)],
                             [-28]+[-27]*8+[-28])
        for i in range(10000):
            self.assertLessEqual(abs(wave(i+1)-wave(i)), 1)
        with self.assertRaises(ValueError):
            site(-1)

    def test_visits(self):
        for j, s, p, cut in itertools.product(
                (-75, -29, -28, -4, 0, 8, 39), (0, 17, 258), (1, 7, 33, 1 << 24), (0, 19, 555)):
            t = visit(j, s, p, cut)
            self.assertGreater(t, max(s, cut))
            self.assertEqual((t-s) % p, 0)
            self.assertEqual(site(t), j+t)
        with self.assertRaises(ValueError):
            visit(-5, 0, 0, 1)

    def test_acquisition(self):
        # Absolute marker dates differ by powers of two. Missing earlier
        # or intermediate occurrences do not change the inferred start.
        for i, j, cut in ((9, 13, 141), (9, 17, 512), (13, 17, 5772)):
            a, b = (1 << i)+1-cut, (1 << j)+1-cut
            w = "0"*a+MARK+"0"*(b-a-len(MARK))+MARK
            self.assertIsNone(acquire(w[:-1]))
            self.assertEqual(acquire(w), cut)

    def test_persistent_rings(self):
        for n in (4, 7, 10):
            for u in range(1, (1 << n)-1):
                w = f"{u:0{n}b}"
                self.assertEqual(set(advance(w+w[:2])), {"0", "1"})
        # Period three violates the hypothesis.
        self.assertEqual(advance("10010"), "111")
