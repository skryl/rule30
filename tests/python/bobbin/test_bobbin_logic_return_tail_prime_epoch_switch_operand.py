"""Independent 3-bit operands and positive naturals in a moving Rule 30 prefix."""

from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_chain as chain


def trace(exe, cases):
    data = ''.join(f'{load} {duration}\n' for load, duration in cases)
    out = run([exe], text=True, input=data, capture_output=True, check=True).stdout
    return [list(map(int, line.split())) for line in out.splitlines()]


def bit(word, index):
    return word >> index & 1


def digits(word):
    return tuple(bit(word, j) for j in (13, 14, 18, 21, 22, 25))


def bias(x):
    return int(4 <= x <= 6)


def setting(x, y):
    return x + 8*(y-bias(x))


class SwitchOperandTest(TestCase):
    @classmethod
    def setUpClass(cls):
        src = Path(chain.__file__).with_name('epoch_switch_prefix.cpp')
        cls.cases = list(product(range(8), range(1, 9)))
        with TemporaryDirectory() as tmp:
            exe = Path(tmp)/'prefix'
            run(['g++', '-std=c++17', '-O3', str(src), '-o', str(exe)], check=True)
            cls.baseline, = trace(exe, [(19, 62+64*71)])
            # Starting controller 3. Load the reference phase before
            # the first increment, then restart each run separately.
            jobs = [(cls.baseline[64*setting(x, y)-16], 78+64*10) for x, y in cls.cases]
            cls.runs = trace(exe, jobs)

    def test_reference(self):
        words, = chain.trace([19], 78, width=27)
        self.assertEqual(self.baseline[:79], words)
        self.assertEqual(len(self.baseline), 63+64*71)
        taps = []
        for j in range(8):
            diff = self.baseline[16 << j] ^ self.baseline[0]
            taps.append((diff & -diff).bit_length()-1)
        self.assertEqual(taps, [7, 9, 13, 14, 18, 21, 22, 25])
        self.assertEqual([bit(self.baseline[62+64*x], 21) for x in range(8)],
                         [bias(x) for x in range(8)])

    def test_arithmetic(self):
        # Learn one code on the reference orbit, then test all 64
        # installed pairs. Only the bottom three bits of y are decoded.
        table = {}
        for n in range(64):
            q, x = divmod(n, 8)
            table[digits(self.baseline[62+64*n])] = x, (q+bias(x)) % 8
        self.assertEqual(len(table), 64)
        self.assertEqual(len(self.runs), len(self.cases))
        low = {}
        for (x, y), words in zip(self.cases, self.runs):
            self.assertEqual(len(words), 79+64*10)
            lower = tuple(word % (1 << 21) for word in words)
            self.assertEqual(lower, low.setdefault(x, lower))
            for k in range(11):
                word = words[78+64*k]
                self.assertEqual(table[digits(word)], (x, y % 8))
                self.assertEqual(bit(word, 21), y % 2)
                y += (0, 0, 0, 1, 0, 0, -1, 1)[x]
                self.assertGreaterEqual(y, 0)
                x = (x+1) % 8

    def test_decrement_readback(self):
        seen = set()
        for (x, y), words in zip(self.cases, self.runs):
            if x != 6:
                continue
            before, written, later = (words[j] for j in (78, 142, 206))
            self.assertNotEqual(bit(before, 21), bit(written, 21))
            result = bit(written, 21)
            self.assertEqual(result, (y-1) % 2)
            self.assertEqual(bit(written ^ later, 22), result)
            seen.add((result, bit(written, 22), bit(written, 25)))
        self.assertEqual(seen, set(product(range(2), repeat=3)))
