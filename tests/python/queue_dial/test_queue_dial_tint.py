import unittest

from research.general.rule30.rule30 import Program, words
from research.queue_dial.tint.queue_dial_tint import Visit, replay, rotate


class Tint(unittest.TestCase):
    def test_same_stream_opposite_outcomes(self):
        p = Program(("1",))
        _, x, stop, size = replay(p, "0", 256)
        _, y, loop, _ = replay(p, "1", 256)
        self.assertEqual(size, 513)
        self.assertEqual(x, y)
        self.assertEqual(stop, [Visit(96, (0, False)), Visit(256, (0, True))])
        self.assertEqual(loop, [Visit(128, (2, True))])
        self.assertEqual(y[32], (0, True))
        self.assertEqual(y[256], (0, True))

    def test_generated(self):
        _, _, visits, size = replay(Program(("0",)), "1", 2048)
        self.assertEqual(size, 4097)
        self.assertEqual([v.tick for v in visits], [257, 1537, 4097])
        self.assertEqual([v.token for v in visits], [(2, True), (0, False), (0, True)])

    def test_every_appointment_is_gated(self):
        for w in words(2):
            _, feed, visits, _ = replay(Program(("",)), w, 256)
            first = next(i for i, packet in enumerate(feed) if packet)
            self.assertEqual(feed[first], (0, True))
            if not w:
                self.assertEqual(visits, [Visit(first, (0, True))])
            else:
                self.assertTrue(all(v.age > first for v in visits))

    def test_two_phases(self):
        _, feed, _, _ = replay(Program(("0", "1")), "1", 512)
        self.assertEqual(feed[128], (0, True))
        self.assertEqual(feed[256], (1, True))
        self.assertEqual(feed[384], (0, False))
        self.assertEqual(feed[512], (2, True))

    def test_local_color_update(self):
        for c in range(3):
            for flag in (0, 1):
                a, b = rotate(int(c == 1), int(c == 2), flag)
                self.assertEqual(a+2*b, (c+flag) % 3)
