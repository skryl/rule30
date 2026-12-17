import unittest

from research.general.branches.branch import INVERSE_EXE
from research.drum.pitch_logic_intake_delay.drum_pitch_logic_intake_delay import DELIVER as SINGLE
from research.drum.pitch_logic_intake_relay.drum_pitch_logic_intake_relay import DELIVER, dates, install, replay
from research.general.orbits.orbits import EXE


class RelayTests(unittest.TestCase):
    def test_clock_and_delivery(self):
        self.assertEqual(len(DELIVER), 162)
        self.assertEqual([i for i in range(54)
                          if DELIVER[3*i:3*i+3] != SINGLE[3*i:3*i+3]], [46, 47])
        self.assertEqual(dates(1, 8), (0, 2, 4, 9, 27, 45, 90, 252))
        for p in (0, 1, 7, 100):
            s = dates(p, 30)
            self.assertTrue(all(b >= a+2 for a, b in zip(s, s[1:])))
            self.assertTrue(all(b == p+9*a+8 for a, b in zip(s, s[3:])))

    def test_same_background(self):
        base, seq, active = install(0)
        for u in range(4):
            row, control, visits = install(u)
            self.assertEqual((row.start, control, visits), (base.start, seq, active))
            changed = [row.start+i for i, (a, b) in enumerate(zip(row.data, base.data)) if a != b]
            self.assertEqual(changed, [i for i, v in zip((15, 54), divmod(u, 2)) if v])

    def test_all_four_pairs(self):
        for u in range(4):
            a, c = divmod(u, 2)
            _, slots = replay(u)
            self.assertEqual([s.front for s in slots], [c, 0, a, 0, a ^ c]+[0]*4+[c])
            self.assertEqual([slots[i].rear for i in (0, 2, 4, 9)], [a, a ^ c, c, a])
            self.assertEqual([i for i, s in enumerate(slots) if s.reports[0] == "1"],
                             ([], [0, 9], [4], [2])[u])

    def test_write_one_lane_preserves_the_other(self):
        for u in range(4):
            q, b = divmod(u, 2)
            for v in (0, 1):
                _, s = replay(u, writes={0: v}, right="10110")
                self.assertEqual(int(s[0].data[8]), b)
                self.assertEqual([(s[j].front, s[j].rear, int(s[j].data[8])) for j in (2, 4, 9)],
                                 [(q, q ^ v, q), (q ^ v, v, q ^ v), (v, q, v)])

    def test_zero_offset(self):
        _, s = replay(3, offset=0)
        self.assertEqual([i for i, r in enumerate(s) if r.front], [0, 2, 8])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_three_overlapping_returns(self):
        for u in range(4):
            _, s = replay(u, count=6)
            self.assertEqual([s[i] for i in (0, 2, 4)], [s[i] for i in (9, 27, 45)])
        _, s = replay(0, count=6, writes={0: 1, 2: 1})
        self.assertEqual([s[i].front for i in (0, 2, 4, 9, 27, 45)], [0, 0, 1, 0, 1, 1])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_scalar_and_alternate_east(self):
        self.assertEqual(replay(1)[1], replay(1, backend="scalar", right="101")[1])

    def test_invalid(self):
        for p, n in ((0, 0), (-1, 4)):
            with self.assertRaises(ValueError):
                dates(p, n)
        with self.assertRaises(ValueError):
            replay(4)
        for w in ({3: 1}, {9: 0}, {2: -1}):
            with self.assertRaises(ValueError):
                replay(0, writes=w)


if __name__ == "__main__":
    unittest.main()
