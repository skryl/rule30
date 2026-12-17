import unittest

from research.transit.instruction.transit_instruction import ROOT
from research.transit.panel.transit_panel import (CUT, FINISH, TICKS, Command, SHARED, UPPER, apply,
                           catalog, compact, crossing, intervention, observation,
                           replay_crossing, schedule, short, verify_pair)


class PanelTest(unittest.TestCase):
    def test_all_alignments(self):
        for r in range(32):
            lib = catalog(crossing(r))
            self.assertEqual(lib.early.keys(), lib.late.keys())
            self.assertEqual(len(lib.early), 1024)
            self.assertEqual(len(lib.sense), 32)
            self.assertTrue(all(t < CUT for t in lib.early.values()))
            self.assertTrue(all(CUT <= t < FINISH for t in lib.late.values()))
            self.assertTrue(all(FINISH <= t < TICKS for t in lib.sense.values()))

    def test_arbitrary_scripts(self):
        commands = tuple(Command(i & 1, i >> 1 & 3, i >> 3, 15-(i % 16)) for i in range(128))
        for j in (UPPER, SHARED):
            lib = short(j)
            dates = schedule(lib, commands, len(commands))
            for initial in range(16):
                x, expected = initial, compact(initial)
                for cmd, q in zip(commands, dates, strict=True):
                    self.assertEqual(compact(apply(lib.rows[q.load], x)), expected)
                    probe = cmd.probe >> (expected & 3) & 1
                    expected = cmd.step(expected)
                    self.assertEqual(compact(apply(lib.rows[q.write], x)), expected)
                    def changed(t):
                        return (apply(lib.rows[t], x) ^ apply(lib.rows[t], x ^ 8)) >> 4
                    self.assertEqual(changed(q.sense) ^ changed(q.write), probe)
                    x = apply(lib.rows[-1], x)

    def test_short_dates(self):
        self.assertEqual(observation(UPPER, 1).write, 54264)
        self.assertEqual(observation(SHARED, 2).load, 74256)
        self.assertEqual(observation(SHARED, 2).write, 85884)

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_native(self):
        for r in (0, 31):
            replay_crossing(r, catalog(crossing(r)), "auto")
        rows = verify_pair()
        self.assertEqual(rows[0][54264] >> 3 & 1, 1)
        self.assertEqual(compact(rows[0][85884] >> 3), 2)
        self.assertEqual(intervention(1, 0), (1, 0))
        self.assertEqual(intervention(1, 1), (0, 1))


if __name__ == "__main__":
    unittest.main()
