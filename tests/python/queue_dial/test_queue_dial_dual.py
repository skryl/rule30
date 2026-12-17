import unittest

from research.queue_dial.dual.queue_dial_dual import CORRECTION, HEAD, MASKS, STEADY, contacts, diagnostic, guards


class DialDualTest(unittest.TestCase):
    def test_guards(self):
        self.assertEqual(len(STEADY), 16)
        self.assertEqual(len(CORRECTION), 4)
        for m in MASKS:
            early = contacts(m)
            self.assertEqual(len(early), 2)
            for z in early:
                self.assertEqual(guards(z), (True, False))
                self.assertEqual(guards(z ^ HEAD), (True, False))
        for z in (*STEADY, *(w << 17 for w in CORRECTION)):
            self.assertEqual(guards(z), (False, True))
            self.assertEqual(guards(z ^ HEAD), (False, True))

    def test_single_flip(self):
        for m in MASKS:
            for z in contacts(m):
                diagnostic(z, m)
