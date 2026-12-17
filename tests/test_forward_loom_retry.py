import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_bobbin.overview.forward_loom_bobbin import halt, order, span
from research.forward_loom.retry.forward_loom_retry import (ANCHOR, PHASE, STRIDE, packet, reference, replay,
                                schedule, step, wheel)
from research.general.orbits.orbits import EXE


class RetryTests(unittest.TestCase):
    def test_identical_transitions(self):
        for k in (0, 1, 8):
            for i in range(9):
                q = i
                r = i
                self.assertEqual(schedule(0, k, True), order(0, k))
                for op in schedule(0, k, False):
                    q = step(op, q)
                for op in schedule(0, k, True):
                    r = step(op, r)
                self.assertEqual(q, r)
                self.assertEqual(packet(i)[4:8] == "0110", i == PHASE["e"])

    def test_arbitrary_delay(self):
        for d in range(4):
            for n in range(3):
                p = wheel(d, n)
                t = len(p)+d
                self.assertEqual(t-halt(d), span(d)*(n+1)-1)
                z = reference(d, "w", t+1, p)
                self.assertEqual(z.sent, tuple(range(halt(d), t+1)))
                self.assertEqual(z.missed, z.sent[:-1])
                self.assertEqual(z.alarms, (t*STRIDE+ANCHOR,))
                self.assertFalse(reference(d, "x", t*2+3, p).sent)

    def test_multiple_losses(self):
        for d in range(3):
            p = wheel(d, 0)
            for r in range(4):
                erased = tuple(d+len(p)*(j+1) for j in range(r))
                t = d+len(p)*(r+1)
                z = reference(d, "w", t+1, p, erased)
                self.assertEqual(z.erased, erased)
                self.assertEqual(z.alarms, (t*STRIDE+ANCHOR,))
                self.assertEqual(len(z.sent), len(z.missed)+r+1)
                self.assertFalse(z.tape)
        self.assertFalse(reference(0, "w", 100, "0").alarms)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs native replay")
    def test_contact(self):
        for start, erasures, expected in (("e", (0,), (2,)), ("e", (), (0, 2)),
                                          ("d", (), (2,)), ("x", (), ())):
            z = replay(0, start, 3, "101", erasures, right="101")
            self.assertEqual(z.ticks, 3*STRIDE)
            self.assertEqual(z.alarms, tuple(t*STRIDE+ANCHOR for t in expected))
            self.assertGreater(z.checks, 12288)

    def test_invalid(self):
        for args in ((-1, "x", 2, "0"), (0, "q", 2, "1"), (0, "x", 0, "0"),
                     (0, "w", 2, "2"), (0, "d", 2, ""), (0, "e", 3, "1", [0, 0]),
                     (0, "e", 3, "1", [1]), (0, "x", 3, "1", [0]), (0, "e", 3, "0", [0])):
            with self.assertRaises(ValueError):
                reference(*args)


if __name__ == "__main__":
    unittest.main()
