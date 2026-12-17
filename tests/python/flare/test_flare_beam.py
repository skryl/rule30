import unittest

from research.flare.beam.flare_beam import certificates, replay
from research.flare.first.flare_first import bit
from research.general.orbits.orbits import first
from research.general.rule30.rule30 import Row


class Beam(unittest.TestCase):
    def test_certificates(self):
        self.assertEqual(certificates(), {(0, 0): 10, (0, 1): 16,
                                          (1, 0): 15, (1, 1): 102})

    def test_all(self):
        for p in range(143):
            for b in (0, 1):
                with self.subTest(p=p, b=b):
                    replay(p, b, "10101110")

    def test_short_contact(self):
        left = "".join(str(bit(123-i)) for i in range(143))

        def alarm(word, tail="0"):
            return first(Row(word, 86, left, tail), "00", 400, site=2, vertical=True)[1]

        for tail in ("0", "1", "11110101", "010101", "001011001"):
            self.assertEqual(alarm("100", tail), 171)
            self.assertIsNone(alarm("000000", tail))
        self.assertEqual(alarm("000001111"), 248)
        self.assertIsNone(alarm("101110000"))
