import unittest

from research.queue_veto.fuseline.queue_veto_fuseline import observe, relay, seed
from research.general.rule30.rule30 import words


class FuseLineTests(unittest.TestCase):
    def test_eastern_tails(self):
        for tail in words(4):
            self.assertEqual(relay(tail, 5), (26, 52, 78, 104, 130))

    def test_one_input_cell(self):
        a = seed(1, 1, 3, False, "101")
        b = seed(1, 1, 3, True, "101")
        self.assertEqual((a.start, a.left, a.right), (b.start, b.left, b.right))
        self.assertEqual([i+a.start for i, (x, y) in enumerate(zip(a.data, b.data))
                          if x != y], [597+858*2])

    def test_admitted(self):
        for early, t in ((False, 6864), (True, 3432)):
            self.assertEqual(observe(1, 1, 3, early, "101")[1:],
                             (int(not early), t, t+26))
        self.assertEqual(observe(1, 1, 3, False, "101", flip=True)[1:],
                         (1, 3432, 3458))
