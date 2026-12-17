from itertools import product
from math import gcd, lcm
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.recurrent.recurrent import _evolve
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.renew_compare.two_renew_compare import bit_gate, decode, event, install, program, replay, stride


class CompressedTest(TestCase):
    def test_bit_gate(self):
        for x, y, state in product(range(2), range(2), (0, 3, 4)):
            packet = PACKETS[state]
            for op in bit_gate(x, y):
                packet = _evolve((packet << 19) | op, 13)
            target = 3 if state == 4 and x != y else state
            self.assertEqual(packet & 255, PACKETS[target])

    def test_independent(self):
        for b in range(6):
            for a, x, y in product((0, 17), repeat=3):
                w = program(a, b, x, y)
                self.assertEqual(len(w), stride(b)*(b+1))
                for k, op in enumerate(w):
                    dt = k % stride(b) % 10
                    if dt != 2:
                        self.assertEqual(program(a, b, 0, y)[k], op)
                    if dt != 6:
                        self.assertEqual(program(a, b, x, 0)[k], op)

    @skipUnless(INVERSE_EXE.is_file(), "requires preload_fast for long cones")
    def test_physical(self):
        for a, b, x, y in [(0, 0, 0, 0), (0, 0, 71, 90), (1, 1, 1, 0), (1, 2, 0, 1),
                           (2, 3, 2, 99), (4, 3, 18, 0), (6, 4, 6, 4), (188, 5, 0, 17),
                           (10**30, 3, 10**50, 10**51+3)]:
            expected = tuple(((x+(a+1)*i) % (b+1), y % (b+1)) for i in range(b+1))
            first = next((i for i, (l, r) in enumerate(expected) if l == r), None)
            self.assertEqual(first is not None, (x-y) % gcd(a+1, b+1) == 0)
            for fixed in (False, True):
                board = install(a, b, x, y, stationary=fixed)
                if not fixed:
                    self.assertLessEqual(len(board.row.data), 13365+211*stride(b)*(b+1))
                r = replay(board)
                self.assertEqual(r.pairs, expected)
                self.assertEqual(r.states, tuple(0 if first is not None and k > first else 4
                                                 for k in range(b+2)))
                if first is None:
                    self.assertEqual(r.hits, ())
                    continue
                self.assertEqual(r.hits, (board.date if fixed else event(b, first),))
                if not fixed:
                    n = decode(a, b, x, y, r.hits[0])
                    self.assertEqual((n-x) % (a+1), 0)
                    self.assertEqual((n-y) % (b+1), 0)
                    self.assertTrue(n-lcm(a+1, b+1) < max(x, y) <= n)

    @skipUnless(INVERSE_EXE.is_file(), "requires preload_fast for long cones")
    def test_raw_intervention(self):
        for fixed in (False, True):
            accept = install(2, 3, 2, 99, stationary=fixed)
            reject = install(3, 3, 0, 1, stationary=fixed)
            for i, j, side in product(range(4), range(2), range(2)):
                activated = replay(reject, flip=(i, j, side))
                self.assertEqual(activated.pairs, ((0, 1),)*4)
                d = reject.date if fixed else event(3, i)
                self.assertEqual(activated.hits, () if j else (d,))
                if i == 3:
                    self.assertEqual(replay(accept, flip=(i, j, side)).hits, ())
