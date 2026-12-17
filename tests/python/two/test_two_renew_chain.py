from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.two.renew_chain.two_renew_chain import install, replay


@skipUnless(INVERSE_EXE.is_file(), "requires preload_fast for mixed control tapes")
class ChainTest(TestCase):
    def test_chain(self):
        for x, y, k, l in [(0, 0, 0, 0), (1, 1, 1, 0), (1, 9, 3, 2),
                            (2, 5, 1, 3), (30, 32, 3, 2), (64, 1, 0, 3)]:
            for phase in (0, 1):
                board = install(1, 1, 1, phase, x, y, k=k, l=l)
                first, second = replay(board)
                self.assertEqual((first.before, second.before), (y, x))
                self.assertEqual(first.value, y+1 if phase else max(y-1, 0))
                self.assertEqual(first.zero, first.value == 0)
                self.assertEqual(second.debit, first.zero)
                self.assertEqual(second.value, max(0, x-1) if first.zero else x+1)
                self.assertEqual(second.hits, (board.date,) if second.value == 0 else ())
                for i in range(k):
                    other, result = replay(board, flip=i)
                    sensitive = y//2//4**i < 2
                    self.assertEqual(first.digits[i] ^ other.digits[i], 2)
                    self.assertNotEqual(other.reread[i], first.reread[i])
                    self.assertEqual((other.before, result.before), (y, x))
                    self.assertEqual(result.debit, other.zero)
                    self.assertEqual(second.debit != result.debit, sensitive)
                    self.assertEqual(second.value != result.value, sensitive)
                    self.assertEqual(result.hits, (board.date,) if result.value == 0 else ())
                    self.assertEqual(second.hits != result.hits, sensitive and x <= 1)
