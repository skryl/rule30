"""Exercise all promised first-digit cases and the finite-state lower bound."""
import unittest

from research.bobbin.logic_return.bobbin_logic_return_valuation import (
    Step, check_step, collision, inspect_exponent, simulate,
)


class Valuation(unittest.TestCase):
    def test_values(self):
        for t in range(4):
            for z in range(2):
                for r, answer in [(1, True), (3, False)]:
                    k = 5**t*(5*z+r)
                    run = simulate(k)
                    self.assertEqual(run.stop, answer)
                    self.assertEqual(len(run.steps), k+t+2)
                    self.assertEqual(run.steps[k], Step('scale', 6**k+3, 4))
                    self.assertEqual(run.steps[-1].low, 4 if answer else 1)
                    self.assertEqual(inspect_exponent(k), (t, answer))

    def test_periods(self):
        for m in range(40):
            for p in range(1, 201):
                i, j = collision(m, p)
                self.assertTrue(m < i < j <= 5*(m+p))
                self.assertEqual((j-i) % p, 0)
                self.assertTrue(inspect_exponent(i)[1])
                self.assertFalse(inspect_exponent(j)[1])

    def test_calls(self):
        self.assertEqual(check_step(Step('scale', 3128, 3)), 116)
        self.assertEqual(check_step(Step('strip', 47_000_001, 1)), 98)

    def test_scope(self):
        for k in [0, 2, 4, 10, 20, -1]:
            with self.assertRaises(ValueError):
                inspect_exponent(k)
            with self.assertRaises(ValueError):
                simulate(k)
        for args in [(0, 0), (-1, 2)]:
            with self.assertRaises(ValueError):
                collision(*args)
        with self.assertRaises(ValueError):
            check_step(Step('scale', 5, 3))
