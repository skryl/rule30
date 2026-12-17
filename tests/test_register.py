"""Check the command compiler in the laboratory frame, including arbitrary seams."""
from itertools import product
import json
from pathlib import Path
import unittest

from research.general.register.register import (BACKGROUND, INSTRUCTIONS, WORDS, compile_fold, compile_gates, compile_nand,
                      discover, drive, fields, run_nand, sample)
from research.general.rule30.rule30 import Row, words


def operands():
    return ("".join(ab) for ab in product("01", repeat=2))


def step(g, ab):
    a, b = map(int, ab)
    low = a if g in (3, 12) else 1-a if g in (6, 9) else 0
    high = (g >> (a+2*b)) & 1
    return f"{low}{high}"


class RegisterTests(unittest.TestCase):
    def test_search(self):
        result = json.loads((Path(__file__).resolve().parents[1] / "results/register.json").read_text())
        self.assertEqual(result, discover())
        self.assertEqual(tuple(result["instructions"]), INSTRUCTIONS)
        self.assertEqual((result["states"], result["actions"]), (7360, 36))

    def test_toffoli(self):
        for (x, a, b), left, right in product(product((0, 1), repeat=3), ("0", "111010"), ("11", "010")):
            initial = Row(f"{x}{a}1{b}00000000", 0, left, right)
            frames = list(initial.cone(0, 7, 4))
            self.assertEqual(frames[2][2:6], (x ^ (a & b), a, 1, b))
            self.assertEqual(frames[4][4:], (x, a, 1, b))

    def test_pulses(self):
        for digits in ("", "1", "03", "122", "0123012130"):
            n = len(digits)
            row = drive(digits, "1010")
            self.assertEqual(row.start, 1-28*n)
            self.assertEqual(len(row.data), 28*n+4)
            for t, cells in enumerate(row.cone(-2*n-10, 0, n)):
                if t < n:
                    u, v = cells[-2-t:len(cells)-t]
                    self.assertEqual(u+2*v, int(digits[t]))
                else:
                    for j in range(-n-10, 1):
                        start = Row("", 0, BACKGROUND[::-1], BACKGROUND)
                        value = list(start.cone(j-t, j-t, t))[-1][0]
                        self.assertEqual(cells[2*n+10+j-t], value)

    def test_programs(self):
        self.assertEqual(tuple(int(fields(ab)[::-1], 2) for ab in ("00", "10", "01", "11")), WORDS)
        for g in range(16):
            for h in range(16):
                commands = set()
                for ab in operands():
                    row = compile_gates(f"{g:x}{h:x}", ab)
                    commands.add(row.data[:-8])
                    t = len(INSTRUCTIONS[g])
                    end = t+len(INSTRUCTIONS[h])
                    samples = list(sample(row, end))
                    mid = step(g, ab)
                    self.assertEqual(samples[t], int(fields(mid)[::-1], 2))
                    self.assertEqual(samples[end], int(fields(step(h, mid))[::-1], 2))
                self.assertEqual(len(commands), 1)

    def test_lab(self):
        for g, ab, tail in product(range(16), operands(), ("0", "10101")):
            src = compile_gates(f"{g:x}", ab)
            row = Row(src.data, src.start, src.left, tail)
            t = len(INSTRUCTIONS[g])
            out = list(row.cone(1-t, 8-t, t))[-1]
            self.assertEqual(out, tuple(map(int, fields(step(g, ab)))))

    def test_folds(self):
        for g in range(16):
            for bits in words(5):
                if not bits:
                    continue
                row = compile_fold(g, bits)
                state = int(bits[0])
                for t, result in enumerate(sample(row, len(bits)+11, n=1)):
                    if 0 < t < len(bits):
                        state = (g >> (state+2*int(bits[t]))) & 1
                    if t < len(bits) or (t-len(bits)+1) % 4 == 0:
                        self.assertEqual(result, state)

    def test_chain(self):
        for bits in ["00", "01", "10", "11", "00101", "11010011", "1000"+"1"*18]:
            expected, v = [], int(bits[0])
            for i, c in enumerate(bits[1:]):
                v = 1-(v & int(c))
                t = 7+12*i
                expected.append((t, 8-t, v))
            end = t+1
            expected.extend((k, 8-k, v) for k in range(end, end+17, 4))
            self.assertEqual(list(run_nand(bits)), expected)
            row = compile_nand(bits)
            for time, cells in enumerate(row.cone(8-end-16, 8, end+16)):
                for tick, site, value in expected:
                    if tick == time:
                        self.assertEqual(cells[site-8+end+16], value)
