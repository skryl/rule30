from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twin_renew import (
    contact, initial, observe, raw_gate, span, stock, wave,
)
from research.general.orbits.orbits import sample


def reference(p, q, program, flip=None):
    value = p & q
    result = str(value)
    for j, op in enumerate(program):
        value ^= int(j == flip)
        value = {"K": value, "F": 1-value, "0": 0, "1": 1}[op]
        result += str(value)
    return result


class TestTwinRenew(TestCase):
    def test_all_forward(self):
        program = "FKF10K"
        for k in (1, 2):
            base = initial(1, 1, program, k)
            for p, q in product(range(2), repeat=2):
                row = initial(p, q, program, k)
                self.assertEqual(int(base.data, 2) ^ int(row.data, 2), (1-p) | ((1-q) << 1))
                self.assertEqual(observe(row, len(program), k)[1], reference(p, q, program))
            for i in range(len(program)):
                self.assertEqual(observe(base, len(program), k, flip=i)[1],
                                 reference(1, 1, program, i))

    def test_same_suffix(self):
        program = "KFF0101"
        row = initial(1, 0, program)
        self.assertTrue(row.data.endswith(initial(1, 0, program[:3]).data))
        for i in (0, 2, 3, 5):
            t, site = contact(1, i)
            width = (len(program)-i)*span(1)
            _, (bits,) = sample(row, [(t, site-width, width)])
            self.assertEqual(int(bits, 2), stock(program[i:]))

    def test_raw_operands(self):
        for p, q in product(range(2), repeat=2):
            for east in (0, 3, 0xDEADBEEF):
                self.assertEqual(raw_gate(p, q, east=east)[1:], (p | q, 1-(p | q)))
        self.assertEqual(raw_gate(0, 1, k=2, east=7)[1:], (1, 0))

    def test_literal_period(self):
        for p, q in product(range(2), repeat=2):
            self.assertEqual(wave(p, q, 4)[1], str(p & q)*5)
            self.assertEqual(wave(p, q, 4, flip=True)[1], str(p & q)+str(1-(p & q))*4)

    def test_reference_and_invalid(self):
        self.assertEqual(observe(initial(1, 1, "F"), 1, backend="python")[1], "10")
        self.assertEqual(observe(initial(1, 0, ""), 0)[1], "0")
        with self.assertRaises(ValueError):
            initial(0, 1, "x")
        with self.assertRaises(ValueError):
            initial(0, 1, "K", 0)
        with self.assertRaises(ValueError):
            raw_gate(2, 1)
        with self.assertRaises(ValueError):
            observe(initial(0, 1, "F"), 1, flip=1)
