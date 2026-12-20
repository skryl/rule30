import unittest

from research.bobbin.logic_return.bobbin_logic_return_weighted import (
    DIGITS, PROGRAMS, delay, install, replay,
)
from research.bobbin.logic_return.bobbin_logic_return_calls import execute
from research.bobbin.logic_return.bobbin_logic_return_race import read
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State
from research.general.rule30.rule30 import words


class WeightedTests(unittest.TestCase):
    def test_short(self):
        for x in words(2):
            for y in words(2):
                weights = [3, 7][:len(y)]
                r = replay(x, y, weights, 4)
                self.assertEqual(r.outcome,
                                 'count' if x == y else 'grow' if x > y else 'cycle')
                self.assertEqual(r.count, 4+sum(weights) if x == y else None)

    def test_large_population(self):
        t = 10**40
        r = replay('101', '101', [0, t, 2*t], initial=t)
        self.assertEqual(r.count, 4*t)

    def test_literal_flanks(self):
        u, v = '3412', '10334'
        raw, node = install('01', '01', [0, 3], 4, u, v, 3)
        _, elapsed, _, raw, node = execute(raw, node, delay('01', '01')+1)
        self.assertEqual(read(raw, node, elapsed),
                         State(3, tuple(map(int, u+'0'*7+v))))

    def test_all_dispatch_arms(self):
        for digit, program in zip(DIGITS, PROGRAMS):
            r = replay('101', '101', [3, 2, 1], digit-1, PROGRAMS)
            self.assertEqual(r.count, 5+digit)
            self.assertEqual(r.target, program)
            self.assertEqual(r.sweeps, 148)

    def test_invalid(self):
        for data in [('x', '', []), ('', '0', []), ('0', '1', [-1])]:
            with self.assertRaises(ValueError):
                replay(*data)
        with self.assertRaises(ValueError):
            replay('', '', [], 2, PROGRAMS)


if __name__ == '__main__':
    unittest.main()
