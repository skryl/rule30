"""Finite replays of the all-input 11101 and 0011 detectors."""
import unittest

from research.compass_bell.crest_ribbon import compass_bell_crest_ribbon as r
from research.general.rule30.rule30 import words


class RibbonTest(unittest.TestCase):
    def test_layout(self):
        self.assertEqual(r.verify_layout(11), 4095)
        self.assertEqual(r.layout(""), [])
        self.assertEqual(r.layout("1"), [("1", "1"), ("1", "0")])
        self.assertEqual(r.layout("10"), [("0", "1"), ("1", "0")])
        self.assertEqual(r.layout("101"), [("0", "1"), ("0", "1")])
        self.assertEqual(r.layout("0011010"), [("0", "1")]*4+[("1", "0")])

    def test_geometry(self):
        for w in words(5):
            x = r.board(w)
            n = len(w)+2
            self.assertEqual((x.start, len(x.data), len(x.left), x.right),
                             (9, 4647+1606*len(w), 143, "0"))
            self.assertEqual(x[r.end(n)], 1)
            self.assertEqual("".join(str(x[r.cap(n)+i]) for i in range(8+len(w))),
                             "00001101"+w)
            for i, (a, b) in enumerate(r.layout(w)):
                self.assertEqual((x[r.anchor(i)+12], x[r.anchor(i)+13]), (int(a), int(b)))

    def test_full_orbits(self):
        seen = set()
        for w in words(4):
            s = r.replay(w, True, "python")
            if s.first_mark is None:
                seen.add(w)
                self.assertIsNone(s.first_sign)
                self.assertIsNone(s.first_alarm)
                self.assertEqual(s.first_after_change, s.changed_at+18)
                self.assertEqual(s.sign_after_head, s.head_changed)
                self.assertEqual(s.alarm_after_head, s.head_changed+29)
            else:
                self.assertEqual(s.first_sign+29, s.first_alarm)
                self.assertEqual(s.first_sign, s.head_changed)
                if s.alarm_after_head is not None:
                    self.assertGreaterEqual(s.alarm_after_head, s.head_changed+40)
                self.assertEqual(s.first_alarm, s.changed_at+18)
                self.assertEqual(s.first_mark, 3*(s.contacts-1)+1)
        self.assertEqual(len(seen), 7)
        self.assertTrue({"", "0", "00", "101", "0011"} <= seen)

    def test_ragged(self):
        for w, first in (("0101", 1), ("0011", None), ("10", 4), ("0011010", 13),
                         ("0011011", None), ("1", 1)):
            r0 = r.replay(w, backend="python")
            self.assertEqual(r0.first_mark, first)
        self.assertNotEqual(r.board("0101"), r.board("0011"))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            r.layout("10X")
        with self.assertRaises(ValueError):
            r.board("X")
        with self.assertRaises(ValueError):
            r.replay("", extra=-1)


if __name__ == "__main__":
    unittest.main()
