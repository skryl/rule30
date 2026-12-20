from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twin_race import (
    CODES, MINUS, PLUS, contact, initial, monitor, observe, register, watch,
)
from research.general.orbits.orbits import sample


def reference(state, program, flip=None):
    emissions = ""
    for i, bit in enumerate(program):
        value = int(state == 3)
        emissions += str(value)
        payload = (2, 3, 3, 4, 3)[state]
        if value ^ (i == flip):
            payload = (4, 0, 0, 4, 0)[payload]
        state = (0, 1, 3, 4, 2)[payload]
        if bit == "1":
            state = (4, 0, 0, 4, 0)[state]
    value = int(state == 3)
    emissions += str(value)
    k = len(program)
    seen = "1"*(2*k - (134*k+132)//133)
    return emissions, seen + str(1-value if flip != k else value)


class TestTwinRace(TestCase):
    def test_balanced(self):
        for k in (1, 2, 4):
            base = initial(1, 1, k)
            for p, q in product(range(2), repeat=2):
                x = initial(p, q, k)
                self.assertEqual(x.left, base.left)
                self.assertEqual(int(base.data, 2) ^ int(x.data, 2), (1-p) | ((1-q) << 1))
                for flip in (False, True):
                    u = (p & q) ^ int(flip)
                    count = 2*k if u else 2*k+3
                    self.assertEqual(monitor(x, count, flip=flip)[1],
                                     str(p & q) + "1"*(count-1) + str(1-u))

    def test_balanced_words(self):
        pairs = 4
        n = 713*(2*pairs+2)
        _, (raw,) = sample(initial(0, 1, pairs//2), [(5, 5-21-n, n)])
        expected = ([PLUS, MINUS]*pairs + [MINUS, MINUS])
        self.assertEqual(int(raw, 2), sum(w << (713*i) for i, w in enumerate(expected)))

    def test_all_states(self):
        common = register(0, "0").left
        self.assertEqual(len(common), 713)
        for program in ("0", "01", "111", "000"):
            x = register(0, program)
            self.assertEqual(x.left, common)
            for state in range(5):
                row = register(state, program)
                self.assertEqual(row.left, common)
                self.assertEqual(int(row.data, 2) ^ int(x.data, 2), (CODES[0] ^ CODES[state]) << 2)
                self.assertEqual(observe(row, len(program))[1:], reference(state, program))

    def test_early_and_terminal_interventions(self):
        program = "000"
        k = len(program)
        for state in (0, 2, 3):
            x = register(state, program)
            for i in range(k+1):
                self.assertEqual(observe(x, k, flip=i)[1:], reference(state, program, i))
        x = register(0, program)
        self.assertEqual(observe(x, k)[1:], ("0101", "110"))
        self.assertEqual(observe(x, k, flip=0, stop=9)[2], "111111")
        self.assertEqual(contact(0), (14, -13))
        self.assertEqual(watch(6), (11988, -5170))

    def test_homogeneous(self):
        for program in ("00", "101"):
            t, p = contact(len(program))
            width = 713*9
            for state in (0, 3):
                x = register(state, program)
                _, (raw,) = sample(x, [(t+4, p-15-width, width)])
                self.assertEqual(int(raw, 2), sum(MINUS << (713*i) for i in range(9)))

    def test_invalid_and_scalar(self):
        self.assertEqual(observe(register(0, "0"), 1, backend="python")[1:], ("01", "0"))
        with self.assertRaises(ValueError):
            register(0, "x")
        with self.assertRaises(ValueError):
            register(5, "10")
        with self.assertRaises(ValueError):
            initial(0, 1, 0)
        with self.assertRaises(ValueError):
            observe(register(0, "0"), 1, stop=1)
        with self.assertRaises(ValueError):
            observe(register(0, "0"), 1, flip=2)
