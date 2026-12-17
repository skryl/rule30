from math import gcd
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.two.renew_sign.two_renew_sign import install, replay


@skipUnless(INVERSE_EXE.is_file(), "requires preload_fast for mixed control tapes")
class SignedTest(TestCase):
    def test_choice(self):
        for a, b, x, y, n, k in [
                (0, 0, 1, 4, 0, 0), (1, 1, 1, 0, 1, 0), (1, 1, 1, 0, 1, 3),
                (1, 1, 1, 1, 1, 3), (1, 1, 1, 0, 0, 2), (1, 1, 1, 0, 9, 3),
                (3, 1, 0, 1, 128, 4), (2, 3, 2, 99, 127, 3)]:
            board = install(a, b, x, y, n, k)
            self.assertEqual((board.row.left, board.row.right), ("10", "0"))
            for flip in (None, "sign"):
                trace = replay(board, flip=flip)
                debit = ((x-y) % gcd(a+1, b+1) != 0) ^ (flip is not None)
                expected = max(0, n-1) if debit else n+1
                self.assertEqual(trace.debit, debit)
                self.assertEqual(trace.before, n)
                self.assertEqual(trace.value, expected)
                self.assertEqual(trace.zero, expected == 0)
                self.assertEqual(trace.hits, (board.date,) if trace.zero else ())
                high = n//2-int(debit)
                self.assertEqual(trace.digits, tuple(high//4**j % 4 for j in range(k)))
                self.assertEqual(trace.reread, tuple(d//2 for d in trace.digits))

    def test_reread(self):
        for n in (0, 1, 2, 9, 15, 127):
            board = install(1, 1, 1, 0, n, 3)
            ordinary = replay(board)
            for i in range(board.width):
                edited = replay(board, flip=i)
                self.assertEqual(ordinary.before, edited.before)
                self.assertEqual(ordinary.debit, edited.debit)
                self.assertEqual(ordinary.digits[:i], edited.digits[:i])
                self.assertEqual(ordinary.digits[i] ^ edited.digits[i], 2)
                self.assertEqual(edited.reread, tuple(d//2 for d in edited.digits))
                self.assertEqual(ordinary.zero != edited.zero, n//2//4**i < 2)
                self.assertEqual(edited.hits, (board.date,) if edited.zero else ())

    def test_limits(self):
        with self.assertRaises(ValueError):
            install(1, 1, 1, 0, 8, 1)
        with self.assertRaises(ValueError):
            install(1, 1, 1, 0, -1, 1)
