from unittest import TestCase

from research.compass_bell.tandem.compass_bell_tandem import Depth, Pair, replay, schedule


class TestCompassBellTandem(TestCase):
    def test_record(self):
        d = Depth()
        for ray, expected in [(-9, False), (-13, False), (-9, True),
                              (-15, False), (-15, True)]:
            d.update(ray)
            self.assertEqual(d.missed, expected)

    def test_spacing_and_origin(self):
        _, first = schedule([1]*96)
        _, second = schedule([1+(11*k*k) % 8 for k in range(96)], start=807)
        self.assertEqual([r for _, _, r in first], [r for _, _, r in second])
        for i, (a, b, _) in enumerate(first, 1):
            self.assertEqual(b-a, 32*i)

    def test_whole_scan(self):
        self.assertEqual(replay("", "python")[1:], (False, []))
        self.assertEqual(replay("0")[1:], (False, []))
        self.assertEqual(replay("1")[1:], (True, [(25857, 25889, -9)]))

    def test_invalid(self):
        for action in (lambda: Pair(1, 2), lambda: Pair(-1, 12),
                       lambda: schedule([0]), lambda: Pair(1, 3).compare()):
            with self.assertRaises(ValueError):
                action()
