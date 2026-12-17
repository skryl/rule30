from itertools import islice
from random import Random
import unittest

from research.compass_bell_seven_sound.escort.compass_bell_aperture_seven_sound_escort import (
    GUARD, Trial, column, decision, deliveries, exercise, pair, verify_bands,
)
from research.compass_bell.overview.compass_bell import Target
from research.general.rule30.rule30 import Program, Row


class Escort(unittest.TestCase):
    def test_certificates(self):
        self.assertEqual(verify_bands(), (1302, 46))

    def test_raw_delivery(self):
        p = Target(Program(("1",)), 0)
        self.assertEqual(list(islice(deliveries(p, "1", 1640), 3)), [
            Trial(1547, 1634, 98041, 1, 3),
            Trial(1547, 1636, 98161, 3, 3),
            Trial(1547, 1638, 98281, 5, 3),
        ])
        self.assertEqual(next(deliveries(p, "001", 3700)), Trial(3611, 3698, 221881, 1, 3))

    def test_finite_negative(self):
        p = Target(Program(("1",)), 0)
        for word in ("", "0", "000"):
            self.assertIsNone(next(deliveries(p, word, 4000), None))

    def test_decision(self):
        rng = Random(130)
        for d in (210, 213, 227, 253):
            self.assertEqual(exercise(d, rng.getrandbits(300)), ((d+1, True), (d, False)))

    def test_cone(self):
        n = 213
        a, b = pair(n-3, 0x11cc93)
        self.assertEqual(a ^ b, 8)
        for x, bit in ((a, True), (b, False)):
            movie = tuple(column(x, n, n))
            row = Row(f"{x:b}"[::-1], -n)
            expected = tuple(sum(v << j for j, v in enumerate(s)) for s in row.cone(0, 16, n))
            self.assertEqual(movie, expected)
            self.assertEqual(decision(movie, GUARD)[1], bit)
            self.assertIsNone(decision(movie, GUARD ^ 1))

    def test_guards(self):
        with self.assertRaises(ValueError):
            pair(209)


if __name__ == "__main__":
    unittest.main()
