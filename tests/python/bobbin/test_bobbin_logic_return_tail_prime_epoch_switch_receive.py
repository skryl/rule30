"""A returned result selects a higher arithmetic write for four independent loads."""

from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_chain as chain
from tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_operand import (
    digits, trace,
)


class SwitchReceiveTest(TestCase):
    def test_four_choices(self):
        # (literal 14, returned parity 21), lower phase, change at the receiving step
        choices = [((0, 0), 6, -1), ((0, 1), 14, 1), ((1, 0), 8, 1), ((1, 1), 0, 0)]
        cases = list(product(choices, range(1, 5)))
        src = Path(chain.__file__).with_name('epoch_switch_prefix.cpp')
        with TemporaryDirectory() as tmp:
            exe = Path(tmp)/'prefix'
            run(['g++', '-std=c++17', '-O3', str(src), '-o', str(exe)], check=True)
            baseline, = trace(exe, [(19, 62+64*70)])

            def aligned(n):
                return baseline[62+64*n]

            def bias(m, x):
                return digits(aligned(x))[m] ^ digits(aligned(0))[m]

            def amount(m, n):
                q, x = divmod(n, 1 << m)
                return q + bias(m, x)

            table = {digits(aligned(n)): (amount(3, n) % 8, amount(4, n) % 4)
                     for n in range(64)}
            self.assertEqual(len(table), 64)
            jobs = [(aligned(x+16*(y-bias(4, x))), 64*25) for (_, x, _), y in cases]
            words = trace(exe, jobs)

            # The unshifted compiler starts with controller 3. Replace
            # every sampled site at and above target 22 before launching.
            def prefix(x, y):
                n = x+16*(y-bias(4, x))
                return baseline[64*n-16] % (1 << 22)

            extra = []
            for _, x, _ in choices:
                low = prefix(x, 1)
                for y in (2, 3, 4):
                    self.assertEqual(low, prefix(x, y))
                for tail in (0, 1, 18, 31):
                    extra.append((low | tail << 22, 78+64*9))
            replacements = trace(exe, extra)

        self.assertEqual(len(replacements), len(cases))
        for i, ((u, v), _, _) in enumerate(choices):
            rows = replacements[4*i:4*i+4]
            for row in rows:
                start, result, write = (digits(row[78+64*k]) for k in (0, 8, 9))
                self.assertEqual(start[:4], (1, u, 1, 1 ^ v))
                self.assertEqual(result[:4], (1, u, 1, v))
                self.assertEqual(result[4] ^ write[4], 1 ^ (u & v))
            for boundary in zip(*rows):
                self.assertEqual(len({w % (1 << 22) for w in boundary}), 1)
                self.assertEqual(len({w >> 22 for w in boundary}), 4)

        self.assertEqual(len(words), len(cases))
        seen = set()
        for ((inputs, _, change), y), run_words in zip(cases, words):
            u, v = inputs
            for j in range(2):
                start, result, write = (digits(run_words[64*(16*j+k)]) for k in (0, 8, 9))
                self.assertEqual(start[:4], (1, u, 1, 1 ^ v))
                self.assertEqual(result[:4], (1, u, 1, v))
                self.assertEqual(table[start][1], (y+j) % 4)
                self.assertEqual(table[result][0], (table[start][0]+1) % 8)
                self.assertEqual(table[result][0] % 2, v)
                self.assertEqual(table[write][1], (table[result][1]+change) % 4)
                self.assertEqual(result[4] ^ write[4], 1 ^ (u & v))
                seen.add((u, v, result[4], result[5]))
        self.assertEqual(seen, set(product(range(2), repeat=4)))
