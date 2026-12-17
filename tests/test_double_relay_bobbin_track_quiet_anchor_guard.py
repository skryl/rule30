import unittest

from research.double_relay_bobbin_track.quiet_anchor_guard.double_relay_bobbin_track_quiet_anchor_guard import active, locked, phase


class AnchorGuardTest(unittest.TestCase):
    def test_six_reversals(self):
        first, commands, missed, later = locked()
        self.assertFalse(any(q.high for q in first))
        self.assertEqual(len(commands), 8)
        self.assertEqual([q.before for q in missed], [True]*7)
        self.assertEqual([q.high for q in missed], [False]*6+[True])
        self.assertEqual((missed[-1].tick, missed[-1].site), (3933691, 3933663))
        self.assertTrue(later[-1].high)
        self.assertEqual(later[-1].site-missed[-1].site, 2**21)
        self.assertEqual(later[-1].tick-missed[-1].tick, 2**21)
        all_cells = first+commands+missed+later
        self.assertTrue(all(a.tick < b.tick for a, b in zip(all_cells, all_cells[1:])))

    def test_one_reversal(self):
        _, _, missed, later = locked({2})
        self.assertFalse(missed[2].high or later[2].high)
        self.assertTrue(all(p.high for p in missed[3:]+later[3:]))

    def test_first_command_change(self):
        for i in range(7):
            a, b, x, y = active(i)
            self.assertFalse(any(p.high for p in a))
            self.assertEqual([j for j, p in enumerate(b) if p.high], [i])
            self.assertEqual(a[i+1:], b[i+1:])
            self.assertEqual(x[:-1], y[:-1])
            self.assertEqual(x[-1].k, 7-i)
            self.assertEqual(x[-1][:3], y[-1][:3])
            self.assertNotEqual(x[-1].high, y[-1].high)
        with self.assertRaises(ValueError):
            phase(2, 7)


if __name__ == "__main__":
    unittest.main()
