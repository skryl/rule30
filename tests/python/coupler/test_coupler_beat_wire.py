import unittest

from research.coupler.beat.coupler_beat import pin, prepare
from research.coupler.beat_wire.coupler_beat_wire import masks, route, upstream


class WireTests(unittest.TestCase):
    def test_masks(self):
        active = masks()
        self.assertEqual(len(active), 26)
        self.assertEqual(active[0], 0x8000800080008)
        self.assertEqual(active[-1], 0x800080008)

    def test_routes(self):
        self.assertEqual(route(prepare(), 14, 9)[1:], (None, [None]*10))
        for word in ("0", "010", "0111111", "0000110100"):
            row = prepare(word, "101011")
            self.assertEqual(route(row, 2, 10, veto=True)[2], [8+25*j for j in range(11)])
        with self.assertRaises(ValueError):
            route(prepare(), 1, 10, veto=True)

    def test_distant(self):
        row = pin(513)
        _, k, reports = route(row, 164, 11, veto=True)
        self.assertEqual((k, reports[-1]), (163, 1587))
        self.assertEqual(upstream(row, k)[1], [1312-25*j for j in range(32)])
        with self.assertRaises(ValueError):
            upstream(row, k-1)

    def test_different_phases(self):
        for d in (21, 24, 27, 42, 46, 71, 82, 83):
            row = pin(d)
            _, k, reports = route(row, 35, 8)
            self.assertEqual(reports[-1], 8*k+208)
            self.assertEqual(upstream(row, k)[1][-1], 8*k+8-25*((k-4)//5))
