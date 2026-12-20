"""One-pop arithmetic checks with literal repeated blocks and exact binary replay."""
import unittest

from research.bobbin.logic_return.bobbin_logic_return_pressure_short import UNIT
from research.bobbin.logic_return.bobbin_logic_return_tail_factor import (
    EXAMPLE, TWICE, THRICE, Op, next_state, phases, replay,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def send(path, word):
    return tuple(''.join(map(str, xs)) for xs in drive(tuple(map(int, path)), tuple(map(int, word))))


class Factor(unittest.TestCase):
    def test_multipliers(self):
        for s, k in [(TWICE, 2), (THRICE, 3)]:
            for n in range(6):
                self.assertEqual(send(s, '2'*n), (s, '2'*(k*n)))

    def test_branches(self):
        codes = [EXAMPLE, (Op(0, 0, 0, 0), Op(0, 0, 2, 3)),
                 (Op(2, 1, 1, 2), Op(1, 2, 0, 0))]
        for code in codes:
            routes = list(phases(code))
            self.assertEqual(len(routes[0][0]), len(routes[1][0]))
            for b, (p, x, e) in enumerate(routes):
                self.assertEqual('3'+e, p+'3')
                for n in range(4):
                    output = code[b].evaluate(n)-code[b].add
                    self.assertEqual(send(p, UNIT*(5*n+b+1)), (x, UNIT*output))

    def test_raw(self):
        for n, y in [(26, 31), (37, 23)]:
            r = replay(n, 1)
            self.assertEqual((r.sequence, r.sweeps), ((n, y), 138))
            self.assertGreater(r.commands, r.bits)

    def test_partial(self):
        x = 26
        for y in (31, 37, 23):
            x = next_state(EXAMPLE, x)
            self.assertEqual(x, y)
        for n in (-4, 0, 23, 14):
            with self.assertRaises(ValueError):
                next_state(EXAMPLE, n)
        with self.assertRaises(ValueError):
            Op(1, -1, 0, 0).clock()
