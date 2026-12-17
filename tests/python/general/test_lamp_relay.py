"""Remote lamps, literal all-tick alarms and their physical provenance."""
import unittest

from research.general.lamp_relay import lamp_relay as relay


class TestLampRelay(unittest.TestCase):
    def test_controller(self):
        for pulse, expected in enumerate(((0x3EA, 10), (0x11577, 19))):
            self.assertEqual(relay.route(pulse), expected)
            j = relay.ORIGIN[pulse]
            self.assertEqual(expected[0] >> j & 7, 0 if pulse else 7)
        self.assertEqual(relay.WALL, sum((relay.column(i) & 1) << (17-i)
                                         for i in range(18)))
        self.assertEqual(relay.MATCH >> 18, 19)

    def test_raw_inputs(self):
        n = 3
        for g in (1, 6, 8, 14):
            base, o, site = relay.seed(n, g, 0, 0, 0xAD, 96)
            for a, b in ((1, 0), (0, 1), (1, 1)):
                z, i, k = relay.seed(n, g, a, b, 0xAD, 96)
                self.assertEqual((o, site), (i, k))
                self.assertEqual(z ^ base, (a | b << 2) << (o+934+15*n))
                self.assertEqual(z >> (o+4268+70*n), 0xAD)

    def test_distinct_preimage(self):
        tail = relay.Tail(0, 7, 0, 0x77)
        req = relay.requests(0)
        for state in reversed(req[-11:]):
            tail = relay.pull(tail, state)
        self.assertEqual((tail.offset, tail.period), (26, 7))
        self.assertEqual(tail.first(35), 0x73D167B6F)
        self.assertEqual(tail.cycle.bit_count(), 5)
        for t in range(8):
            self.assertNotEqual(sum(relay.column(j) >> t & 1 for j in range(8, 15)), 5)

    def test_period(self):
        tail = relay.background(0)
        self.assertEqual((tail.offset, tail.period, tail.cycle),
                         (26523, 56, 0x9FD15DDF236419))
        z, k = relay.western(0, tail.offset+4*tail.period)
        self.assertEqual(int(f"{z:0{k+1}b}"[::-1], 2), tail.first(k+1))

    def test_all_gates(self):
        changed = set()
        for g in range(16):
            for j in range(4):
                a, b = j & 1, j >> 1
                result = relay.replay(0, g, a, b, 0x1769471F, 152)
                self.assertEqual(bool(result.low), bool(g >> j & 1))
                self.assertEqual(bool(result.high), bool(result.low))
                changed.update(result.changed)
                if result.low:
                    self.assertGreaterEqual(result.low[0], result.launch+8)
                    self.assertLess(result.low[0], result.launch+1208)
                    self.assertLess(result.high[0], result.launch+1216)
        self.assertNotIn(0, changed)
        self.assertTrue({1, 2, 4}.issubset(changed))

    def test_fixed_truth_changes_later_date(self):
        # A single data cell changes, yet both trajectories select the same station.
        p = relay.replay(0, 14, 1, 0, 1, 25)
        q = relay.replay(0, 14, 1, 1, 1, 25)
        self.assertEqual((p.site, q.site), (13, 13))
        self.assertEqual(p.low[:2], (4287, 4319))
        self.assertEqual(q.low[:2], (4287, 4343))
        self.assertIn(4327, q.high)
        self.assertNotIn(4327, p.high)

    def test_distance_and_long_suffix(self):
        suffix = 1 << 160 | 29
        result = relay.replay(11, 6, 1, 0, suffix, 340)
        self.assertEqual(result.launch, 4263+770)
        self.assertGreaterEqual(len(result.low), 2)
        self.assertGreaterEqual(len(result.high), 2)
        other = relay.replay(11, 6, 1, 1, suffix, 340)
        self.assertFalse(other.low or other.high)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            relay.replay(-1)
        with self.assertRaises(ValueError):
            relay.replay(g=16)
        with self.assertRaises(ValueError):
            relay.replay(rounds=0)
        with self.assertRaises(ValueError):
            relay.replay(suffix=-1)


if __name__ == "__main__":
    unittest.main()
