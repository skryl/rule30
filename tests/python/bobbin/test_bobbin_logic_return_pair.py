import unittest
from itertools import product

from research.bobbin.logic_return.bobbin_logic_return_pair import (
    CLOCK, Machine, TIMES, fold, replay, stack, sums,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


class PairTests(unittest.TestCase):
    def test_pressure(self):
        self.assertEqual(len(TIMES), len(CLOCK))
        for n in (0, 1, 11):
            word = (0,)*n
            for p in map(int, TIMES):
                cursor, word = send(p, word)
                self.assertEqual(cursor, p)
            self.assertEqual(word, (0,)*(5*n))

    def test_code_faithful(self):
        for length in range(7):
            values = {}
            for data in product(range(3), repeat=length):
                for base in (0, 1, 2, 5, 10**35):
                    v = stack(data, base)
                    self.assertNotIn(v, values)
                    values[v] = (data, base)
                    for i in data:
                        q, digit = divmod(v, 5)
                        self.assertEqual(digit, (3, 1, 4)[i])
                        v = q+(4 if i == 0 else 3)
                    self.assertEqual(v, base+5)

    def test_write_all_symbols(self):
        for a, b in product('01', repeat=2):
            r = replay(a, b)
            self.assertEqual(r.sweeps, 59)
            self.assertEqual(r.stack_count, 28+3*(int(a)+int(b)))

    def test_binary_read_back(self):
        r = replay('01', '10', depth=1)
        self.assertEqual((r.stack_count, r.readout, r.remaining), (141, (1,), 31))
        self.assertEqual(r.sweeps, 176)

    def test_separate_compilers(self):
        m = Machine()
        a, b = m.west('01'), m.east('10', 0)
        self.assertEqual(a, m.west('01'))
        self.assertEqual(b, m.east('10', 0))
        self.assertNotEqual(a, m.west('00'))
        self.assertNotEqual(b, m.east('01', 0))
        self.assertEqual(fold(sums('10', '11')), 2)

    def test_invalid(self):
        for args in [('0', ''), ('A', '1'), ('0', '0', -1), ('1', '1', 4, 3),
                     ('0', '0', 0, 1, True)]:
            with self.assertRaises(ValueError):
                replay(*args)


if __name__ == '__main__':
    unittest.main()
