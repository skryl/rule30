import unittest

from research.compass_bell_seven_sound.rivet_encore.compass_bell_aperture_seven_sound_rivet_encore import (
    CASES, WIDTH, original, reference, strip, verify,
)


class Encore(unittest.TestCase):
    def test_recovery(self):
        self.assertEqual(reference().bit_length(), 2226)
        self.assertEqual(reference() >> 2178, original.reference() >> 2178)
        self.assertEqual(strip("high", 124) ^ original.strip("high", 124), 1 << 2177)
        for t in (124, 882, 916):
            self.assertEqual(strip("miss", t), original.strip("high", t))

    def test_local_contacts(self):
        for mode, levels in (("high", "1111"), ("low", "0100"), ("early", "1001"),
                             ("miss", "1101"), ("later", "1110"), ("both", "1100")):
            sites = ((0, 20), (98, 15), (124, -22), (882, 0))
            seen = "".join(str(strip(mode, t) >> (WIDTH+k) & 1) for t, k in sites)
            self.assertEqual(seen, levels)
        delta = strip("high", 124) ^ strip("early", 124)
        self.assertEqual(delta & -delta, 1 << 2177)

    def test_reports(self):
        self.assertEqual({k: verify(k) for k in CASES}, dict(
            high=124778, low=None, early=None, miss=127469, later=124778, both=None))
