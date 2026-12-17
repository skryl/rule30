import unittest

from research.moving_reel.bead.moving_reel_bead import records, replay, trace
from research.general.orbits.orbits import EXE


class BeadTests(unittest.TestCase):
    def test_commands(self):
        for i in range(4):
            for j in range(4):
                for b in (0, 1):
                    taps, last, empty = trace(i, j, b)
                    self.assertEqual(len(taps), min(i, j)+1)
                    self.assertEqual([p.residue for p in taps],
                                     [2-(b ^ (n % 2)) for n in range(len(taps))])
                    self.assertEqual(empty is not None, j <= i and b == j % 2)
                    if j <= i:
                        self.assertEqual(last.residue, 3 if empty is not None else 4)
                        self.assertLess(taps[-1].tick, last.tick)
                        self.assertEqual(len(last.appended), 0 if empty is not None else 2)

    def test_record_pair(self):
        for i, j in [(0, 1), (1, 0), (2, 2)]:
            u, v = records(i, j, 0), records(i, j, 1)
            self.assertEqual(len(u), len(v))
            self.assertEqual(sum(x != y for x, y in zip(u, v)), 2)

    def test_physical(self):
        a, b = replay(0, 0, 0, "python"), replay(0, 0, 1, "python")
        self.assertEqual((a.empty, a.alarm, a.edits), (2859, 10894, 3))
        self.assertEqual((b.empty, b.alarm, b.edits), (None, None, 3))

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_two_passes(self):
        a = replay(1, 1, 1, exhaustive=True)
        self.assertEqual((a.empty, a.alarm, a.edits), (13704, 16328, 52))
        self.assertEqual([q.tick for q in a.taps], [13086, 13587])
        self.assertEqual(a.reread.tick, 13688)
        self.assertIsNone(replay(0, 1, 1).alarm)

    def test_invalid(self):
        for args in [(-1, 1, 0), (0, -1, 0), (0, 1, 2)]:
            with self.assertRaises(ValueError):
                records(*args)
