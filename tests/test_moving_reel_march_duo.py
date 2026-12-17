import unittest

from research.moving_reel.march_duo.moving_reel_march_duo import HIDDEN, install, layer, replay


class MarchDuoTest(unittest.TestCase):
    def test_all_gates_and_operands(self):
        for gate in range(16):
            for pair in range(4):
                a, b = divmod(pair, 2)
                x = replay(f"{gate:x}", a, b, east="110010001111001", delays=[pair])
                self.assertEqual(x.history, (f"{a}{b}", f"{b}{gate >> pair & 1}"))

    def test_common_west(self):
        h = layer(6, 3, bytearray())
        self.assertEqual(len(h), 203+26*3)
        self.assertEqual(h, layer(6, 3, bytearray([1, 0, 1]))[:len(h)])
        x = install("6", 0, 0, turns=1)
        y = install("6", 1, 1, turns=3)
        self.assertEqual([j for j in range(-671, 24) if x[j] != y[j]], [11, 12])

    def test_storage(self):
        for i, v in enumerate(HIDDEN):
            a, b = divmod(i, 2)
            self.assertEqual(v % (1 << 26), 0x2dd284a)
            self.assertEqual(v >> 28 & 1, b)
            self.assertEqual(v >> 35 & 1, a & b)
            self.assertEqual((v >> 35 & 1) or not (v >> 39 & 1), a)

    def test_fixed_and_loop(self):
        self.assertEqual(replay("6", 1, 0, full=True).history, ("10", "01"))
        r = replay("6", 0, 1, turns=3, delays=[2])
        self.assertEqual(r.history, ("01", "11", "10", "01"))
        self.assertEqual((r.last_tick, r.last_origin), (1588, -737))

    def test_variable_wait(self):
        r = replay("60f9", 1, 0, delays=[0, 2, 19, 1])
        self.assertEqual(r.history, ("10", "01", "10", "01", "10"))
        self.assertEqual((r.last_tick, r.last_origin), (2828, -1338))
        self.assertEqual(replay("", 0, 1).history, ("01",))

    def test_invalid(self):
        for args in (dict(delays=[1, 2]), dict(delays=[-1]), dict(turns=1, full=True)):
            with self.assertRaises(ValueError):
                install("f", 0, 0, **args)
