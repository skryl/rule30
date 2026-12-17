import unittest

from research.queue_dial.cursor.queue_dial_cursor import Read, replay
from research.general.rule30.rule30 import Program


class Cursor(unittest.TestCase):
    def test_generated_high(self):
        _, reads, empty = replay(Program(("1",)), "1", 2, west=2)
        self.assertFalse(empty)
        self.assertEqual(reads, [Read(129, -1, -8, -8, -4, 225),
                                 Read(1025, -8, -15, -15, -12, 1793)])

    def test_generated_low(self):
        _, reads, empty = replay(Program(("0",)), "1", 2)
        self.assertTrue(empty)
        self.assertEqual([r.high for r in reads], [True, False])
        self.assertEqual(reads[1].decision, 1537)

    def test_shrinking(self):
        _, reads, empty = replay(Program(("",)), "010", 4)
        self.assertTrue(empty)
        self.assertEqual([r.high for r in reads], [False, True, False])
        self.assertEqual(len({r.rear for r in reads}), 1)
        self.assertEqual(reads[-1].decision, 24577)

    def test_rule_rotation(self):
        _, reads, empty = replay(Program(("", "1")), "01", 2)
        self.assertFalse(empty)
        self.assertEqual([r.high for r in reads], [False, True])
        self.assertEqual(reads[0].rear, reads[1].rear)

    def test_empty(self):
        self.assertEqual(replay(Program(("1",)), "", 3)[1:], ([], True))
