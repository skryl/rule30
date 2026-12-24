import unittest

from research.coupler.stripe_switch.coupler_stripe_switch_tower import decode, replay
from research.general.orbits.orbits import EXE


YES = "0010000101101000000101110000"
NO = "1010111100100011111010000001"


class SwitchTowerTests(unittest.TestCase):
    def test_unknown_phase(self):
        for raw, expected in ((YES, (1, 49916)), (NO, (0, 23942))):
            for d in (0, 3, 14, 27):
                word = raw[d:]+raw[:d]
                changes = "".join(str(int(a != b)) for a, b in zip(word, word[1:]+word[:1]))
                self.assertEqual(decode(word), expected)
                self.assertEqual(decode(changes, True), expected)

    def test_invalid(self):
        for data in ("", "00", "1"*14, "1"*42, "1"*27+"x"):
            with self.assertRaises(ValueError):
                decode(data)
        with self.assertRaises(ValueError):
            decode("1"+"0"*27, True)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for upper controllers")
    def test_site_zero(self):
        self.assertEqual(replay()[1:], (YES, NO, 100002, 100003))
