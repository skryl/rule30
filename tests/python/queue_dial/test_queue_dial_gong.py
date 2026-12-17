import unittest

from research.queue_dial.gong.queue_dial_gong import replay
from research.general.rule30.rule30 import Program


class Gong(unittest.TestCase):
    def test_generated(self):
        _, heard, checks = replay(Program(("1",)), "1", 3)
        self.assertEqual(heard, [(129, 1), (1025, 1), (8193, 1)])
        self.assertEqual(checks, 0)
        self.assertEqual(replay(Program(("0",)), "1", 2)[1], [(129, 1), (769, 0)])

    def test_pop_guard(self):
        for bit in ("0", "1"):
            _, heard, checks = replay(Program(("",)), "0"+bit, 2)
            self.assertEqual(heard[-1][1], int(bit))
            self.assertEqual(heard[-1][0]-heard[0][0], 160)
            self.assertEqual(checks, 1)

    def test_longer_appendant(self):
        self.assertEqual(replay(Program(("10",)), "1", 2)[1], [(1025, 1), (40961, 1)])

    def test_stopped(self):
        with self.assertRaises(ValueError):
            replay(Program(("",)), "0", 2)
