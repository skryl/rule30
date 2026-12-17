import unittest

from research.queue_dial.coast.queue_dial_coast import replay
from research.general.rule30.rule30 import Program


class Coast(unittest.TestCase):
    def test_generated_high(self):
        _, d = replay(Program(("1",)), "1", 2, west=1, diagnostic=True)
        self.assertEqual([e.start for e in d], [385, 17409])
        self.assertEqual([e.key for e in d], [-4, -12])
        self.assertEqual(d[1].entry, d[0].key)
        self.assertTrue(d[1].high)

    def test_generated_low(self):
        _, d = replay(Program(("0",)), "1", 3, diagnostic=True)
        self.assertEqual([e.start for e in d], [385, 17153])
        self.assertEqual([e.pauses for e in d], [13, 6])
        self.assertFalse(d[1].high)

    def test_steering(self):
        for w in ("01", "10"):
            _, d = replay(Program(("",)), w, 3, diagnostic=True)
            self.assertEqual([int(e.high) for e in d], list(map(int, w)))
            for e in d:
                pairs = list(zip(e.samples[::2], e.samples[1::2], strict=True))
                self.assertTrue(all(x[2] == y[2] for x, y in pairs[:-1]))
                self.assertNotEqual(pairs[-1][0][2], pairs[-1][1][2])
