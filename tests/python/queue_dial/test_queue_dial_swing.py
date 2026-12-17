import unittest

from research.queue_dial.swing.queue_dial_swing import replay
from research.general.rule30.rule30 import Program


class Swing(unittest.TestCase):
    def test_crossings(self):
        _, reads, empty, writes = replay(Program(("1",)), "10", 2, west=4)
        self.assertFalse(empty)
        self.assertEqual([y.high for y in reads], [True, False])
        self.assertEqual([marker for marker, _ in writes], [0, 0, -1536])
        self.assertEqual([xs.index(min(xs))+1 for _, xs in writes], [2, 3, 4])
        self.assertEqual(reads[1].rear, min(writes[-1][1]))

    def test_regenerated(self):
        for rule in ("0", "1"):
            _, reads, empty, writes = replay(Program((rule,)), "1", 2)
            self.assertEqual(reads[1].high, rule == "1")
            self.assertEqual(empty, rule == "0")
            self.assertEqual(reads[1].rear, min(writes[1][1]))

    def test_shrinking(self):
        _, reads, empty, writes = replay(Program(("",)), "010", 4)
        self.assertTrue(empty)
        self.assertEqual(len(reads), 3)
        self.assertEqual([marker for marker, _ in writes], [0, -192, -1728])

    def test_empty(self):
        self.assertEqual(replay(Program(("1",)), "", 3)[1:], ([], True, []))
