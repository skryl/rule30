"""Check the local pieces and forced initial bits of the fitted receiver."""
import unittest

from research.general.lamp_stop import spool


class LampStopSpool(unittest.TestCase):
    def test_gate_and_contact(self):
        for word in ("", "0", "10101", "01001"):
            result = spool.check(word)
            p = int(word.count("0") % 2 == 0)
            self.assertEqual(result.carry, p)
            self.assertEqual(result.gate[1][2], str(p))
            self.assertEqual(result.gate[2][1], "0")
            self.assertEqual(result.comparison[-1], str(1-p))
            self.assertEqual(result.synthetic_break, 2651 if p else None)

    def test_shadow(self):
        self.assertEqual(spool.any_suffix(), 32)
        a, b = (spool.check(w, r=1, extra=30).shadow for w in ("0110", "0111"))
        for offset in (-4, -20, -22):
            self.assertNotEqual(a[offset], b[offset])


if __name__ == "__main__":
    unittest.main()
