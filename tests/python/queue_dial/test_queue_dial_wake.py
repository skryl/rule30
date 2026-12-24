import unittest

from research.general.rule30.rule30 import Program, words
from research.queue_dial.wake.queue_dial_wake import replay


class Wake(unittest.TestCase):
    def test_empty_and_small_inputs(self):
        for w in words(2):
            _, feed, stopped, final, count = replay(Program(("",)), w, 3, west=1)
            self.assertEqual([v.high for v in feed], [b == "1" for b in w])
            self.assertTrue(stopped)
            self.assertEqual(final, count)

    def test_generated_zero(self):
        _, feed, stopped, final, count = replay(Program(("0",)), "1", 3)
        self.assertEqual([v.high for v in feed], [True, False])
        self.assertEqual([v.rear for v in feed], [128, 1024])
        self.assertEqual([v.new for v in feed], [15, 19])
        self.assertTrue(stopped)
        self.assertEqual(final-feed[-1].release, feed[-1].rear)
        self.assertEqual(final, count)

    def test_generated_ones(self):
        _, feed, stopped, final, count = replay(Program(("1",)), "1", 3, west=2)
        self.assertEqual([v.high for v in feed], [True]*3)
        self.assertEqual([v.contact for v in feed], [196, 1544, 12299])
        self.assertFalse(stopped)
        self.assertEqual(final, count)
        for x, y in zip(feed, feed[1:]):
            self.assertEqual(x.new, y.old)
            self.assertEqual(x.release+6*x.rear, y.start)
            self.assertGreater(y.new//2, x.new//2)

    def test_contact_on_inherited_pair(self):
        _, feed, stopped, _, _ = replay(Program(("0",)), "00", 3)
        a = feed[0]
        self.assertEqual((a.old, a.new), (8, 9))
        self.assertEqual(a.departure, a.contact)
        self.assertTrue(stopped)

    def test_phase_rotation(self):
        _, feed, stopped, _, _ = replay(Program(("0", "1")), "10", 3, stride=127)
        self.assertEqual([v.slot for v in feed], [0, 1, 0])
        self.assertEqual([v.high for v in feed], [True, False, False])
        self.assertFalse(stopped)  # Three live commands. No timeout was attempted.
