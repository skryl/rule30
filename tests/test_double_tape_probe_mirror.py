"""A direction reversal at a measured zero, with width growth on every step."""

import unittest

from research.double_tape.probe_mirror.double_tape_probe_mirror import TICK, replay
from research.general.orbits.orbits import EXE


class Mirror(unittest.TestCase):
    def check_trace(self, n, commands, **kwargs):
        trace = replay(n, commands, **kwargs)
        self.assertEqual(len(trace.transfers), len(commands))
        expected = n
        for c, transfer in zip(commands, trace.transfers):
            u = transfer.before
            self.assertEqual(u.value, expected)
            self.assertEqual(u.wait == 0, expected == 0)
            self.assertEqual(transfer.plus, c == "+")
            self.assertLess(transfer.visits, 13*u.period)
            self.assertGreaterEqual(transfer.visits, 2*u.period)
            if transfer.old is not None:
                self.assertEqual(transfer.old.value, expected)
                self.assertEqual(transfer.old.event, transfer.new.start)
                self.assertNotEqual(transfer.old.plus, transfer.new.plus)
                self.assertEqual(transfer.new.event+transfer.old.wait+1, transfer.end)
            expected = expected+1 if c == "+" else max(0, expected-1)
            self.assertEqual(transfer.low, expected % 8)
        self.assertEqual(trace.final.value, expected)
        self.assertEqual(trace.final.wait == 0, expected == 0)
        return trace

    def test_switches(self):
        trace = self.check_trace(7, "+--+")
        self.assertEqual([s.visits for s in trace.transfers], [17, 161, 65, 429])
        self.assertEqual(trace.edits, [(32768, 32767), (131072, 131071)])
        self.assertEqual(trace.transfers[-1].new.wait, 32)

    def test_zero_hold(self):
        trace = self.check_trace(0, "--+--")
        self.assertIsNone(trace.transfers[0].old)
        self.assertIsNone(trace.transfers[-1].old)
        self.assertEqual(len(trace.edits), 1)

    def test_carry(self):
        trace = self.check_trace(15, "+--")
        self.assertEqual([s.before.value for s in trace.transfers], [15, 16, 15])
        self.assertEqual(trace.transfers[1].before.k, 2)

    def test_variable_rays(self):
        trace = self.check_trace(17, "-+-+")
        self.assertGreater(trace.transfers[1].new.wait, 0)
        self.assertEqual(len(trace.edits), 4)
        self.assertTrue(all(t-j == 1 and t % TICK == 0 for t, j in trace.edits))

    def test_auto_strip(self):
        a = self.check_trace(5, "-++-", size=1)
        b = self.check_trace(5, "-++-", size=48)
        self.assertEqual(a.transfers, b.transfers)
        self.assertEqual(a.edits, b.edits)
        self.assertEqual(a.final, b.final)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_full_cone(self):
        self.check_trace(7, "+--+").confirm()

    def test_invalid(self):
        for n, cmds in ((-1, "+"), (0, "X")):
            with self.assertRaises(ValueError):
                replay(n, cmds)
