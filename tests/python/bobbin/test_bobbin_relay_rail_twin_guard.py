from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twin_guard import (
    CODES, GUARDS, MINUS, alarm, cell, initial, observe, pulses, tables, word,
)
from research.general.orbits.orbits import sample


class TestTwinGuard(TestCase):
    def test_short_programs(self):
        for ops in product(CODES, repeat=3):
            x = initial("".join(ops))
            _, (zero, xor, alarms, echoes) = observe(x, len(ops))
            i = 0
            for j, c in enumerate(ops):
                self.assertEqual(int(zero[j]), int(i == 0))
                self.assertEqual(int(xor[j]), int(i == 0) ^ int(c != "-"))
                self.assertEqual(int(alarms[j]), int(i == 0 and c == "-"))
                self.assertEqual(echoes[j], alarms[j])
                if alarms[j] == "1":
                    break
                i += {"+": 1, "-": -1, ".": 0}[c]

    def test_all_tables_and_counts(self):
        for prefix, i in (("", 0), ("+++", 3)):
            for op in ("+", "-"):
                x = initial(prefix+op)
                slot = 2*int(op == "+") + int(i == 0)
                self.assertEqual(tables(x, i), "".join(str((v >> slot) & 1) for v in range(16)))
                self.assertEqual(pulses(x, i, i+1), "1"*i + "0")
        x = initial("+++...---")
        for j, i in enumerate((0, 1, 2, 3, 3, 3, 3, 2, 1, 0)):
            self.assertEqual(pulses(x, j, i+1), "1"*i + "0")

    def test_first_underflow(self):
        for m, n in ((0, 0), (1, 3), (2, 2), (4, 2), (5, 6)):
            program = "+"*m + "-"*n
            x = initial(program)
            self.assertEqual(x.left, initial("").left)
            length = len(program)+2
            alarms = observe(x, length)[1][2]
            self.assertEqual(alarms.find("1"), 2*m if m < n else -1)
        self.assertEqual(alarm(0), (7, -19))
        self.assertEqual(alarm(7), (8932, -3806))

    def test_repeated_stock(self):
        x = initial("+", "+-.")
        self.assertEqual(observe(x, 10)[1][2], "0"*10)
        for j, i in ((0, 0), (2, 2), (4, 1), (6, 1), (8, 2)):
            self.assertEqual(pulses(x, j, i+1), "1"*i + "0")
        program = "++.-"
        y = initial(program)
        for j in range(len(program)):
            t, site = cell(j, 0, 0)
            bits = "".join(CODES[c] for c in program[j:]+".")
            width = 908*len(bits)
            _, (data,) = sample(y, [(t, site-width+1, width)])
            expected = sum((GUARDS[int(c)] | (MINUS << 195)) << (908*i) for i, c in enumerate(bits))
            self.assertEqual(int(data, 2), expected)

    def test_alarm_causal(self):
        for n in (1, 3, 5):
            x = initial("+"*n + "-")
            _, (_, _, alarms, later) = observe(x, n+1)
            self.assertEqual((alarms[-1], later[-1]), ("0", "0"))
            _, (_, _, alarms, later) = observe(x, n+1, flip=n)
            self.assertEqual((alarms[-1], later[-1]), ("0", "1"))

    def test_scalar_and_invalid(self):
        self.assertEqual(observe(initial("-"), 1, backend="python")[1], ("1", "1", "1", "1"))
        with self.assertRaises(ValueError):
            word(3)
        with self.assertRaises(ValueError):
            initial("x")
        with self.assertRaises(ValueError):
            initial("+", "")
        with self.assertRaises(ValueError):
            observe(initial(""), 2, flip=2)
        with self.assertRaises(ValueError):
            pulses(initial(""), 0, 0)
