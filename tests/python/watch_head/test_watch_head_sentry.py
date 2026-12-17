from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, cone, sample
from research.watch_head.sentry.watch_head_sentry import (
    CORE, PANEL, PIN, SPACER, VALID, WRITE, Record, active, board, cycle, frontier, replay,
)
from research.watch_head.siren.watch_head_siren import LEFT


class Sentry(TestCase):
    def test_frontier(self):
        for triggered in (False, True):
            frames = list(frontier(triggered))
            self.assertEqual(len(frames[0]), 3 if triggered else 93)
            for t, frame in enumerate(frames[:20]):
                self.assertEqual(len({x % (1 << 28) for x in frame}), 1)
                for x in frame:
                    if t % 10 in (0, 6):
                        self.assertEqual(x & 1, 0)
                    if t == 13:
                        self.assertEqual(x >> 28 & 1, triggered)
                    self.assertEqual((x >> 24 & 15) == 15, triggered and t == 14)
                    self.assertEqual((x >> 24 & 15) == 6, triggered and t == 19)
            if not triggered:
                self.assertEqual(len(frames[-1]), 36)
                for x in frames[-1]:
                    self.assertEqual(x % (1 << 28), CORE)
                    self.assertIn(x >> 28 & 15, VALID)

    def test_guard(self):
        for y in range(256):
            self.assertEqual(active(y), y in (0x39, 0x59, 0xd9))
            if active(y):
                self.assertEqual(y % 16, 9)
                self.assertFalse(active(y ^ 16))
        for trail in (0, 11, 19, 255, 0xabbadaba):
            for prefix in (0x29, 0x49, 0xc9):
                y = prefix + (trail << 8)
                self.assertFalse(active(y))
                self.assertIn(cycle(y) % 16, VALID)
                self.assertTrue(active(y + 16))

    def test_placement(self):
        a, b = (board(v) for v in (0, 1))
        self.assertEqual((PANEL.P, PANEL.header, PANEL.distance(4)), (64, "1111", 19))
        self.assertEqual((a.age, b.age), (5, 7))
        for m in (a, b):
            self.assertEqual((m.offset, m.cut), (63, 4))
            self.assertEqual((m.row.left, m.row.right), (LEFT, "0"))
            self.assertEqual((m.row.start, len(m.row.data)), (1, 66))
            self.assertEqual(int(cone(m.row, 1, 29)[::-1], 2), CORE)
            self.assertEqual(int(cone(m.row, 29, 44)[::-1], 2), SPACER)
        self.assertEqual(cone(a.row, -155, 44), cone(b.row, -155, 44))
        self.assertEqual((a.row[44], b.row[44]), (0, 1))

    def test_unrestricted_frame(self):
        for v in (0, 1):
            m = board(v)
            ticks = [0, 20, 40, 60]
            frames = list(m.row.cone(1, 126, ticks[-1]))
            y = int(m.row.data[28:][::-1], 2)
            for t in ticks:
                self.assertEqual(frames[t][:28], tuple(map(int, f"{CORE:028b}"[::-1])))
                self.assertEqual(frames[t][28:], tuple(map(int, f"{y:098b}"[::-1])))
                y = cycle(y)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            board(2)
        with self.assertRaises(ValueError):
            replay(1, "clock")

    @skipUnless(EXE.is_file(), "long native replays")
    def test_fixed_detector(self):
        self.assertEqual(replay(0)[1], Record(0, None, 1, 0, 22154, 22159, None, 22630))
        self.assertEqual(replay(1)[1], Record(1, None, 0, 1, 17234, 17239, 25310, None))

    @skipUnless(EXE.is_file(), "long native replays")
    def test_diagnostics(self):
        self.assertEqual(replay(1, "sender")[1],
                         Record(1, "sender", 0, 0, 21814, 21819, None, 22450))
        self.assertEqual(replay(0, "pin")[1],
                         Record(0, "pin", 1, 0, 17234, 17239, 19690, None))
        self.assertEqual(replay(1, "pin")[1],
                         Record(1, "pin", 0, 1, 19354, 19359, None, 19820))

    @skipUnless(EXE.is_file(), "long native replays")
    def test_handoff(self):
        windows = [(*WRITE, 1), (PIN[0], -100, 130)]
        a, b = [sample(board(v).row, windows, "scalar")[1] for v in (0, 1)]
        self.assertEqual((a[0], b[0]), ("1", "0"))
        self.assertEqual(a[1][:-1], b[1][:-1])
        self.assertEqual((a[1][-1], b[1][-1]), ("0", "1"))
