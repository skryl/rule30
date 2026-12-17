from itertools import product
import unittest

from research.bobbin.logic_quotient.bobbin_logic_quotient import (
    CELL, ENTRY, ORDER, ROUTE, fired, program, replay,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class QuotientTests(unittest.TestCase):
    def test_same_code_before_and_after_division(self):
        for n in range(16):
            out = CELL*(n//5) + CELL[:5*(n % 5)]
            self.assertEqual(drive(ENTRY+(0,), (4,)*n), (ENTRY+(n % 5,), out))
            self.assertEqual(drive(ROUTE+(4,), CELL*n), (ROUTE+((n+4) % 5,), out))
        for k in range(4):
            s = ENTRY+(0,) + (ROUTE+(4,))*k
            self.assertEqual(drive(s, (4,)*(2*5**(k+1))), (s, CELL*2))

    def test_every_five_digit_table(self):
        for data in product(range(5), repeat=5):
            for n, value in enumerate(data):
                state = fired(0, n, data)
                self.assertEqual(send(*send(*state)).ones[0], value)

    def test_raw_commands(self):
        for i in range(5):
            data = tuple(5+(i+2*j) % 5 for j in range(5))
            for j in range(5):
                out = replay(0, j+5, data)
                self.assertEqual(out.quotient, 1)
                self.assertEqual(out.high_phase, data[j] % 5)
                self.assertEqual(out.appendant, SOURCE.rules[out.high_phase])

    def test_intervention_is_selective(self):
        data = (1, 11, 21, 31, 41)
        for n, j in product(range(5), repeat=2):
            out = replay(0, n, data, j)
            self.assertEqual(out.erased_phase == 3, n == j)
            self.assertEqual(out.high_phase, 0 if n == j else 1)

    def test_delayed_read(self):
        data = (6, 0, 9, 5, 3)
        self.assertEqual(replay(0, 7, data), (57046, 1, None, 171304, 4, "00110"))
        self.assertEqual(replay(0, 7, data, 2), (57046, 1, 3, 171303, 3, "0"))
        for j in range(5):
            out = replay(1, 5*(5+j), data)
            self.assertEqual(out.high_phase, data[j] % 5)
        self.assertEqual(replay(2, 175, data), (644956, 1, None, 3415624, 4, "00110"))

    def test_uniform_cost_and_domains(self):
        for k in (0, 1):
            empty = len(program(k, 0, (0,)*5))
            args = (3, 5, 8, 1, 9)
            self.assertEqual(len(program(k, 741, args)), empty+30*(741+sum(args)))
            self.assertEqual(sorted(ORDER[k]), list(range(5)))
        for inputs in ((0, -1, (0,)*5), (1, 4, (0,)*5), (0, 0, (1,)*4),
                       (0, 0, (-1,)*5), (0, 0, (0,)*5, 4)):
            with self.assertRaises(ValueError):
                replay(*inputs)


if __name__ == "__main__":
    unittest.main()
