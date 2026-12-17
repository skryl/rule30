"""Independent checks for the all-inverse construction."""
from itertools import product
from unittest import TestCase

from research.queue_veto.trace.queue_veto_trace import layout
from research.queue_veto.uniform.queue_veto_uniform import compile_row, survey


class Uniform(TestCase):
    def test_inverse(self):
        for length in range(4):
            for row in product("01", repeat=length):
                label = "".join(row)
                self.assertEqual(compile_row(label, 0), layout(label))

    def test_exchanges(self):
        for n in (0, 1, 2):
            _, outcomes = survey(n)
            self.assertEqual(len(outcomes), 2**(n+1))
            for key, hit in outcomes.items():
                self.assertEqual(hit, None if key.count("1") % 2 else 3841+2210*n)
        self.assertEqual(survey(1)[1], survey(1, "python")[1])

    def test_fixed_geometry(self):
        lower = compile_row("0001")
        upper = compile_row("1110")
        self.assertEqual(lower[0].start, upper[0].start)
        self.assertEqual(len(lower[0].data), len(upper[0].data))
        self.assertEqual(lower[1:], upper[1:])
        self.assertNotEqual(lower[0].data, upper[0].data)
        with self.assertRaises(ValueError):
            compile_row("02")
        with self.assertRaises(ValueError):
            compile_row("0", -1)
        with self.assertRaises(ValueError):
            survey(-1)
