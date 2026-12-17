import unittest

from research.forward_loom.relay_probe import forward_loom_relay_probe as probe
from research.general.rule30.rule30 import words


class RelayProbeTest(unittest.TestCase):
    def test_every_short_word(self):
        for w in words(10):
            self.assertEqual(len(probe.commands(w)), 2*len(w)+2)
            record = probe.check(w)
            self.assertEqual(record.marked, probe.reference(w))
            if not record.marked and "1" in w:
                self.assertTrue(record.edited)

    def test_shared_script(self):
        for z in words(8):
            u, v = "100"+z, "001"+z
            self.assertEqual(probe.commands(u), probe.commands(v))
            a, b = probe.check(u), probe.check(v)
            self.assertEqual((a.marked, a.edited), (b.edited, b.marked))
            self.assertEqual(a.first_if_marked-a.contact, b.first_if_marked-b.contact)

    def test_two_directions(self):
        for m in range(15):
            for suffix, expect in (("101"*m+"1", True), ("001"+"101"*m, False)):
                a, b = probe.check("100"+suffix), probe.check("001"+suffix)
                self.assertEqual((a.marked, b.marked), (expect, not expect))
                self.assertEqual((a.edited, b.edited), (not expect, expect))

    def test_ordinary_cells(self):
        for w in words(2):
            probe.tap(w)
        self.assertEqual(probe.tap("001") ^ probe.tap("100"), 1)
        self.assertEqual(probe.tap("0011") ^ probe.tap("1001"), 1)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            probe.check("12")
