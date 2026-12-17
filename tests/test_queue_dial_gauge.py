import unittest

from research.queue_dial.gauge.queue_dial_gauge import Controls, rail, replay
from research.general.rule30.rule30 import Program


class Gauge(unittest.TestCase):
    def test_fixed_west(self):
        self.assertEqual(rail(286) >> 143, rail(143))
        self.assertEqual(rail(286) & ((1 << 143)-1), rail(143))

    def test_generated_equal_controls(self):
        table = Program(("1", "0"))
        low = replay(table, "01", 3, west=8)[1][2]
        high = replay(table, "10", 3)[1][2]
        self.assertEqual(low.controls, high.controls)
        self.assertEqual(low.controls, Controls(8192, 65536, 0))
        self.assertEqual((low.a, low.b), (-26, -27))
        self.assertEqual((high.a, high.b), (-27, -26))
        self.assertFalse(low.high)
        self.assertTrue(high.high)
        self.assertEqual(low.six, high.four)
        self.assertNotEqual(low.four, high.four)

    def test_seam(self):
        for b in ("0", "1"):
            _, reads = replay(Program(("",)), b, 2, diagnostic=True)
            self.assertEqual(len(reads), 1)
            self.assertEqual(reads[0].high, b == "1")

    def test_drain(self):
        _, reads = replay(Program(("0",)), "1", 3, diagnostic=True)
        self.assertEqual([d.high for d in reads], [True, False])
