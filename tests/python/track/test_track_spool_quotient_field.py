"""Both physical pulse histories on the full repeating Hold block."""

import unittest

from research import REPO_ROOT
from research.track.spool import quotient, quotient_field as field


class QuotientField(unittest.TestCase):
    def test_certificates(self):
        path = REPO_ROOT/"Rule30"/"TrackSpoolQuotientFieldCheck.lean"
        self.assertEqual(field.lean(), path.read_text())

    def test_every_ray(self):
        latest = [0, 0, 0]
        for i in range(field.WIDTH):
            a = field.reads(False, i)
            b = field.reads(True, i)
            self.assertEqual(a, b)
            self.assertLess(a.operand, a.signal)
            self.assertLessEqual(a.signal, a.gate)
            self.assertLessEqual(a.gate, field.LAST)
            latest = [max(x, y) for x, y in zip(latest, a)]
        self.assertEqual(latest, [7, 1783, 1786])

    def test_marker_changes_field(self):
        self.assertEqual(field.schedule(2387), (2, 9, 12))
        w = "11111111"
        self.assertFalse(quotient.linked(w).alarm)
        self.assertTrue(quotient.linked(w, erase=15).alarm)
        for i in (0, 519, 1193, 1194, 2387):
            slot = field.schedule(i)
            for erase in (None, 15):
                bit = quotient.linked(w, erase=erase).alarm
                signal = field.flight(bit)[0][slot.signal-8*bit]
                self.assertEqual(signal[0] >> i & 1, erase is not None)


if __name__ == "__main__":
    unittest.main()
