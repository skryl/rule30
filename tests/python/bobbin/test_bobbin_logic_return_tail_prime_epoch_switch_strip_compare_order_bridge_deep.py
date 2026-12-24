"""A local report from the third digit, followed by an independent write."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_deep as deep


class StripCompareOrderBridgeDeepTest(TestCase):
    def test_all_five_operands(self):
        station = deep.bridge.Station((deep.bridge.order.write(2, 1, 1),), 1)
        common = set()
        for bits in product((0, 1), repeat=5):
            a, b, c, d, e = bits
            q = ((1-a) | d | e if b else a | (1-d)) if b == c else 1-a
            x = deep.layout(0, bits, station)
            common.add(x.data[:-5])
            self.assertEqual(tuple(x[j] for j in range(167, 172)), bits)
            self.assertEqual((x.left, x.right), (deep.bridge.order.WALL, "0"))
            self.assertEqual(deep.replay(0, bits, station)[1:], (88, q, 326, -91, 1-q, q))
        self.assertEqual(len(common), 1)

    def test_transfer_distance_and_eastern_tail(self):
        station = deep.bridge.Station((deep.bridge.order.write(2, 1, 1),), 1)
        for e in (0, 1):
            for tail in ("", "101111010001110"*7):
                result = deep.replay(3, (1, 1, 1, 0, e), station, tail=tail)
                self.assertEqual(result[1:], (928, e, 1166, 749, 1-e, e))

    def test_select_second_write(self):
        for c, d in ((1, 2), (2, 1)):
            source = (1, 1, 1, 0, 1)
            receiver = deep.bridge.Station((deep.bridge.order.write(c, d, 0),), 0)
            self.assertEqual(deep.replay(0, source, receiver)[-2:], (int(d < c),)*2)

    def test_scalar_and_first_visit(self):
        source = (1, 1, 1, 0, 0)
        station = deep.bridge.Station((), 0)
        self.assertEqual(deep.replay(0, source, station)[1:],
                         deep.replay(0, source, station, "python")[1:])
        # Later ten-zero runs need not have the same value seventeen ticks later.
        row = deep.layout(2, source, station)
        _, raw = deep.sample(row, [(648, 649, 10), (665, 666, 1),
                                   (757, 758, 10), (774, 775, 1)])
        self.assertEqual(raw, ["0"*10, "0", "0"*10, "1"])
