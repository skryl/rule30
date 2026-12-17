import unittest

from research.compass_queue.flare_herald.compass_queue_flare_herald import STARTS, read, replay


class HeraldTest(unittest.TestCase):
    def test_ordinary_and_control(self):
        y = replay(backend="python")
        self.assertEqual(y.packet_starts, STARTS)
        self.assertEqual((y.catch, y.pair_accepts, y.history_accepts), (1230, True, True))
        self.assertEqual((y.first_double_zero_end, y.first_spatial), (1260, 1261))
        x = replay(0, backend="python")
        self.assertIsNone(x.catch)
        self.assertEqual(x.packet_starts, ())
        self.assertIsNone(x.first_double_zero_end)

    def test_four_raw_cells(self):
        for i in range(16):
            value = f"{i:04b}"
            y = replay(stage="write", replacement=value)
            self.assertEqual((y.pair_accepts, y.history_accepts), (value == "0110",)*2)
            self.assertEqual(y.first_spatial, 31+y.catch)

    def test_after_pop(self):
        for i in range(8):
            value = f"{i:03b}"
            y = replay(stage="pop", replacement=value, links=3, backend="python")
            self.assertEqual((y.pair_accepts, y.history_accepts), (value == "010",)*2)
            self.assertEqual(y.first_double_zero_end, 108+y.catch)
            if i == 3:
                self.assertEqual(y.catch, 1461)
                self.assertEqual(len(y.packet_starts), 8)

    def test_wire(self):
        y = replay(stage="wire")
        self.assertEqual(y.catch, 2209)
        self.assertEqual(y.first_spatial, 2240)
        self.assertFalse(y.pair_accepts or y.history_accepts)

    def test_first_pulse_only(self):
        miss, hit = "0"*25, "0"*23+"10"
        self.assertEqual(read([miss, hit]), (0, False, False))
        self.assertEqual(read(["1"*16+"0"*9]*24+[hit]), (24, True, True))

    def test_invalid(self):
        for bit, stage, value in [(0, "write", "0110"), (1, "pop", "11"),
                                   (1, "write", "2"), (1, "wire", "1")]:
            with self.assertRaises(ValueError):
                replay(bit, stage=stage, replacement=value)


if __name__ == "__main__":
    unittest.main()
