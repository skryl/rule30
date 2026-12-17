from unittest import TestCase

from research.coupler.fixed_pair.coupler_fixed_pair import geometry, replay, sites
from research.coupler.rank.coupler_rank import changed


class TestFixedPair(TestCase):
    def test_changed_clearance(self):
        for a, gap in enumerate((3, 7)):
            lane = 0x81800 | (a << 10)
            self.assertEqual(changed(lane, 32), 10)
            self.assertEqual(changed(lane, 64), 10-gap)

    def test_common_station(self):
        for k, expected in ((0, (1, 1)), (1, (4, 3)), (2, (2, 2)), (9, (3, 8))):
            gaps, measured, tail = geometry(k)
            self.assertEqual(gaps, expected)
            self.assertEqual(measured, (gaps[0], gaps[0], gaps[1], gaps[1]))
            result = replay(gaps[1], tail)
            self.assertEqual(result[1:], replay(gaps[1], tail, backend="python")[1:])
            contact, wire, report = result[1:]
            self.assertEqual(contact, 2+max(0, (gaps[1]-2)//2))
            self.assertEqual(wire, contact+(9 if gaps[1] == 1 else 2))
            self.assertEqual(report, contact+(87 if gaps[1] == 1 else 74)+129*(contact+1))

    def test_all_adjacent_tails(self):
        for tail in range(16):
            self.assertEqual(replay(1, f"{tail:04b}", 0)[1:], (0, 9, 216))

    def test_longer_corridors(self):
        for gap in (4, 5, 6, 7, 16, 21):
            _, contact, wire, _ = replay(gap, "1011010001"*4, 1)
            self.assertEqual(wire, contact+2)

    def test_moving_strip(self):
        for gap in (1, 2, 3, 4, 5, 6, 7, 12, 13, 22, 23, 24, 25):
            h = max(0, (gap-2)//2)
            self.assertEqual(sites(gap, h),
                             1 if gap == 1 or gap % 4 >= 2 else 3-gap % 2)
            replay(gap, "01011011011", 0)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            sites(11, -1)
        with self.assertRaises(ValueError):
            geometry(-1)
        with self.assertRaises(ValueError):
            replay(0)
