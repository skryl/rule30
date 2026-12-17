import unittest

from research.queue_dial.portico.queue_dial_portico import replay
from research.general.rule30.rule30 import Program


class Portico(unittest.TestCase):
    def test_exact(self):
        for word in ("0", "1"):
            _, _, _, delay, hot = replay(Program(("",)), word)
            self.assertEqual(hot, int(word))
            self.assertEqual(delay, 16344-16*hot)

    def test_generated_small_scale(self):
        for bit in ("0", "1"):
            _, _, _, delay, hot = replay(Program((bit,)), "1", n=1, reduced=4)
            self.assertEqual(hot, int(bit))
            self.assertEqual(delay, 1408-256*hot)
