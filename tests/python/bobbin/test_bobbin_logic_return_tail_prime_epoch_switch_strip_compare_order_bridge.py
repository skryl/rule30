"""Ordinary Rule 30 across separated comparison and latch programs."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge as bridge


class StripCompareOrderBridgeTest(TestCase):
    def test_recovered_comparison(self):
        west = []
        for a, b in ((2, 1), (1, 2)):
            source = bridge.Station((bridge.order.compare(a, b),), 0)
            target = bridge.Station((bridge.order.write(2, 1, 1),), 1, 3)
            _, row, events = bridge.replay(source, 0, [target])
            self.assertEqual(bridge.link(*source.port, 3), (2541, 4130, 464))
            self.assertEqual(events, ((221, 3934, int(a <= b), 0, int(a <= b)),
                                      (2762, 2345, int(b < a), 1, int(a <= b))))
            self.assertEqual((row.left, row.right), (bridge.order.WALL, "0"))
            west.append(row.data[:1-row.start])
        self.assertEqual(*west)

    def test_fresh_count(self):
        source = bridge.Station((), 1)
        for c, d in ((1, 2), (2, 1)):
            target = bridge.Station((bridge.order.write(c, d, 0),), 0)
            _, _, events = bridge.replay(source, 1, [target])
            self.assertEqual(events[-1][2:], (int(d < c), 0, int(d < c)))

    def test_literal_and_scalar(self):
        source = bridge.Station((), 0)
        target = bridge.Station((), 1)
        _, x, events = bridge.replay(source, 0, [target])
        self.assertEqual(bridge.replay(source, 0, [target], "python")[1:], (x, events))
        _, y, alt = bridge.replay(source, 1, [target])
        gap = bridge.link(*source.port, 0)[1]
        self.assertEqual([i for i in range(x.start, gap+3) if x[i] != y[i]], [gap+1])
        self.assertEqual((events[-1][4], alt[-1][4]), (1, 0))

    def test_inverse(self):
        pairs = ((1, 1), (0, 1), (0, 0), (1, 0), (0, 1))
        final = "101001101100010111100100101"
        data = bridge.inverse(pairs, final)
        for a, b in pairs:
            bits = [b, a, *map(int, data)]
            data = "".join(str(u ^ (v | w)) for u, v, w in zip(bits[2:], bits[1:], bits))
        self.assertEqual(data, final)
