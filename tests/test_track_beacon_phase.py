import unittest

from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout, Row
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import Builder
from research.track.beacon_phase.track_beacon_phase import COMPARE, payload, radix, replay, series


class Phase(unittest.TestCase):
    def test_nonunits(self):
        for base in (0, 2, 5, 8):
            for n in range(31):
                for m in (1, 6, 12, 20):
                    self.assertEqual(series(base, n, m), sum(base**i for i in range(n)) % m)

    def test_literal(self):
        layout = Layout((Row("prefix", True, (0,), (0, 0)),))
        p = layout.literal()
        m = 13*128
        total = 0
        for b in reversed(p):
            total = (int(b)+5*total) % m
        self.assertEqual(payload(layout, 5, m), total)
        builder = Builder(layout.N)
        w = builder.join(builder.run(i) for i in (-7, 1, -10))
        total = 0
        for b in reversed("0"*7+p+"0"*10):
            for c in reversed("01000000" if b == "1" else "10000000"):
                total = (2+16384*int(c)+8*total) % m
        self.assertEqual(radix(layout, [w], 8, 2, 16384, m), (total,))

    def test_script(self):
        loop, halt = replay()
        self.assertEqual(loop.at_branch.pc, 2)
        self.assertEqual(loop.at_branch.step(COMPARE).pc, 2)
        self.assertEqual(halt.at_branch.pc, 3)
        self.assertEqual(halt.at_branch.step(COMPARE), halt.at_branch)
        self.assertEqual(loop[2:], halt[2:])
        self.assertEqual(loop[2:], (221365452069591646208, 1688723, 936230,
                                    2425088, 3, 9320614531549))

    def test_control(self):
        # A swap always preserves length, but arbitrary swaps can change phase.
        u, v = replay(6, 7)
        self.assertEqual(u.raw_length, v.raw_length)
        self.assertNotEqual(u.beacon_age % 29, v.beacon_age % 29)


if __name__ == "__main__":
    unittest.main()
