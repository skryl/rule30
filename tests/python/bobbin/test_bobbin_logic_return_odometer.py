from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_odometer import (
    BLOCK, EXAMPLE, PAIR_ROWS, ROUTE, UNIT, addition, controller, encode, run,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class OdometerTests(TestCase):
    def test_all_addresses(self):
        for k in range(4):
            for x in range(5**k):
                for n in (0, 1, 4, 5, 2*5**k+3):
                    carry, address = divmod(x+n, 5**k)
                    expected = address, carry
                    self.assertEqual(addition(k, x, n), expected)
                    waits = [(x+i) % 7 for i in range(k)]
                    self.assertEqual(addition(k, x, n, pair=True, waits=waits), expected)
                    self.assertEqual(len(encode(k, x, PAIR_ROWS, waits)), 29*k+2*sum(waits))

    def test_moving_the_cut(self):
        self.assertEqual(drive(ROUTE, BLOCK), (ROUTE, UNIT))
        for n in range(31):
            m, i = divmod(n, 5)
            self.assertEqual(drive(ROUTE+(0,), BLOCK*n),
                             (ROUTE+(2*i % 5,), BLOCK*m+BLOCK[:5*i]))

    def test_binary_program(self):
        for i in range(5):
            a = run(EXAMPLE, 10+i)
            self.assertEqual(a.length, 84685+125*i)
            self.assertEqual(a.quotient, 2)
            self.assertEqual(a.phases, (2*i % 5, EXAMPLE[i]))
            if i == 3:
                self.assertEqual(a.commands, (1767091, 1767424))
                self.assertEqual(a.appendants, ('00100', '00110'))
        self.assertEqual(run((0, 0, 0, 0, 0), 0).phases, (0, 0))
        self.assertEqual(run((2, 3, 4, 4, 4), 1).phases, (2, 3))

    def test_invalid_inputs(self):
        for args in [(0, 1, 0), (2, 25, 1), (1, -1, 1), (2, 4, -1)]:
            with self.assertRaises(ValueError):
                addition(*args)
        for pair, waits in [(False, [1]), (True, []), (True, [-1])]:
            with self.assertRaises(ValueError):
                addition(1, 0, 1, pair=pair, waits=waits)
        for table in [(1, 1, 1), (1, 1, 1, 1, 5)]:
            with self.assertRaises(ValueError):
                controller(table)
