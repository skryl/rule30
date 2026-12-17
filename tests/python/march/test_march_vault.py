import unittest
from itertools import product

from research.march.vault.march_vault import GATES, HOLD, LOAD, RECORD, inputs, replay


def outcomes(command, token):
    a, arm, b = command
    pending = {arm+(token << 13)}
    for t in range(26):
        c = a >> t & 1
        if not c and any((w & 1) != (b >> t & 1) for w in pending):
            raise AssertionError("unprotected western continuation")
        pending = {((2*x+c) ^ (x | (x >> 1))) % (1 << 26)
                   for u in pending for x in (u, u+(1 << 26))}
    return {w % 8192 for w in pending}


class VaultTests(unittest.TestCase):
    def test_complete_tables(self):
        for i, w in enumerate(RECORD):
            pins = int(inputs(i % 2, i // 2)[::-1], 2)
            self.assertEqual(outcomes(LOAD, pins), {w})
            self.assertEqual(outcomes(HOLD, w), {w})
            for f, c in enumerate(GATES):
                v = RECORD[1-((f >> i) & 1)]
                self.assertEqual(outcomes(c, w), {v})

    def test_all_gates(self):
        for f, x, y in product(range(16), range(2), range(2)):
            _, states = replay(x, y, 3, f, 2)
            self.assertEqual(states[-1] >> 8 & 1, f >> (x+2*y) & 1)

    def test_infinite_tape_prefix(self):
        for x, y in product(range(2), repeat=2):
            _, states = replay(x, y, 512, tail="10110")
            self.assertEqual(states[1:], [RECORD[x+2*y]]*513)

    def test_full_patch(self):
        for x, y in product(range(2), repeat=2):
            _, held = replay(x, y, 17, 6, 7, full=True)
            self.assertEqual(held[-1] >> 8 & 1, x ^ y)
