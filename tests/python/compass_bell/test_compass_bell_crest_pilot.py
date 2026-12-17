"""Pilot on raw tapes, with a separate check of all three tests per one."""
import unittest

from research.compass_bell.crest_pilot import compass_bell_crest_pilot as p
from research.general.rule30.rule30 import words


class PilotTest(unittest.TestCase):
    def test_three_layers(self):
        for w in words(9):
            calls = p.requests(w)
            self.assertEqual(len(calls), 7*max(1, len(w)))
            hit = p.padded.aligned.source(p.PILOT, 2, w)[1]
            if hit is None:
                self.assertNotIn("1", calls)
            else:
                m = max(1, len(w))
                self.assertIn(calls.index("1"), range(m*(2**hit-1), m*(2**(hit+1)-1)))

    def test_raw_rows(self):
        for w in words(2):
            p.replay(w, 0, "python")
        yes = p.replay("100", 0, "python")
        self.assertEqual((yes.command, yes.generation, yes.sign, yes.alarm), (5, 2, 2585, 2614))
        no = p.replay("110", 0, "python")
        self.assertEqual((no.sign, no.alarm), (None, None))
        self.assertEqual(no.patch, 21358)

    def test_read(self):
        contact = p.replay("10", 1, "python")
        self.assertEqual(contact.decoded, ((0, "10"), (2, "10--")))


if __name__ == "__main__":
    unittest.main()
