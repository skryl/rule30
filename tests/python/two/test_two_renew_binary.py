from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.recurrent.recurrent import _evolve
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.renew_binary.two_renew_binary import install, issue, replay


class BinaryProgram(TestCase):
    def test_literals(self):
        for k in range(5):
            code = tuple(issue(0, k))
            self.assertEqual(len(code), 10+7*k)
            for i in range(k+1):
                mask = tuple(issue(2**i, k))
                delta = {j: a ^ b for j, (a, b) in enumerate(zip(code, mask)) if a != b}
                self.assertEqual(delta, {3+7*(i-1) if i else 0: 1 << 18})
            for n in range(2**(k+1)):
                for debit in (False, True):
                    packet = PACKETS[4 if debit else 0]
                    for q in issue(n, k):
                        packet = _evolve((packet << 19) | q, 13)
                    expected = 0 if debit and n == 0 else 3 if debit and n == 1 else 4
                    self.assertEqual(packet & 255, PACKETS[expected])

    def test_width(self):
        for n, k in [(-1, 1), (2, 0), (32, 4), (0, -1)]:
            with self.assertRaises(ValueError):
                tuple(issue(n, k))


@skipUnless(INVERSE_EXE.is_file(), "requires preload_fast for the long physical replays")
class BinaryPhysical(TestCase):
    def check(self, step, n, c, k):
        raw = (n+1-2*c) % (2**(k+2))
        self.assertEqual((step.before, step.debit), (n, c))
        self.assertEqual((step.early, step.written), (raw, raw))
        self.assertEqual(step.underflow, c and n == 0)
        self.assertEqual(step.zero, c and n <= 1)
        self.assertEqual(step.value, max(n+1-2*c, 0))

    def test_orbit(self):
        for x, y, k, l in [(0, 0, 0, 0), (1, 1, 2, 0), (1, 9, 4, 2),
                            (2, 4, 3, 1), (7, 7, 2, 2), (8, 0, 3, 4)]:
            for c in (0, 1):
                board = install(1, 1, 1, 1-c, x, y, k=k, l=l)
                old = replay(board)
                self.check(old.y, y, c, k)
                self.check(old.x, x, old.y.zero, l)
                self.assertEqual(old.hits, (board.date,) if old.x.zero else ())
                for name, n, width in (("Y", y, k), ("X", x, l)):
                    for i in range(width+1):
                        alt = n ^ (1 << i)
                        raw = replay(board, flip=(name, i, "input"))
                        self.check(raw.y, alt if name == "Y" else y, c, k)
                        self.check(raw.x, alt if name == "X" else x, raw.y.zero, l)
                        self.assertEqual(raw.hits, (board.date,) if raw.x.zero else ())
                        prev = old.y if name == "Y" else old.x
                        if not i or n % 2 != prev.debit:
                            continue
                        written = replay(board, flip=(name, i, "write"))
                        step = written.y if name == "Y" else written.x
                        expected = raw.y if name == "Y" else raw.x
                        self.assertEqual((step.before, step.early), (n, prev.written))
                        self.assertEqual(step.written ^ prev.written, 1 << i)
                        self.assertEqual(step.written, expected.written)
                        self.assertEqual((step.value, step.zero), (expected.value, expected.zero))
                        self.assertEqual(written.hits, raw.hits)
                        if name == "Y":
                            self.assertEqual(written.x, raw.x)
                            changes = c and (y == 1 or alt == 1)
                            self.assertEqual(written.x.value != old.x.value, changes)
                            self.assertEqual(written.hits != old.hits, changes and x <= 1)
