"""The same autonomous queue returns one result on each of two stages."""
from unittest import TestCase

import numpy as np

from research.bobbin.logic_return import bobbin_logic_return_uniform as uniform
from research.bobbin.logic_return.bobbin_logic_return import sweep


class TestOnline(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.first, cls.second = uniform.example()
        cls.code = uniform.compile_program(cls.first, cls.second)

    def test_seed_actions(self):
        for h, seed, size in ((2, uniform.FIRST, 25), (5, uniform.SECOND, 625)):
            q, d = uniform.action(seed, h)
            self.assertTrue(np.array_equal(q, np.arange(5**h)))
            self.assertTrue(np.any(d))
            orbit = uniform.orbit(h, seed, uniform.TILE)
            self.assertEqual(orbit.shape, (5**h, size))
            self.assertFalse(np.any(orbit.reshape(5, -1, size).sum(axis=0) % 5))

    def test_first_free_rows(self):
        rows = uniform.orbit(2, uniform.FIRST, uniform.TILE)[:20]
        for target in np.eye(20, dtype=np.int16):
            self.assertIsNotNone(uniform.solve(rows, target))

    def test_actual_addresses(self):
        self.assertEqual(len(set(uniform.signals(2)[0])), 25)
        self.assertEqual(len(set(uniform.signals(5, self.code[0].text())[0])), 625)

    def test_fixed_program(self):
        base = uniform.replay(self.code, 0)
        for n in (1, 26, 27, 651, 25**8 + 26):
            report = uniform.replay(self.code, n)
            self.assertEqual(report.output, self.first[n % 25]+self.second[n % 625])
            self.assertEqual(report.input_bits, base.input_bits+20*n)

    def test_raw(self):
        n = 26
        raw, node = uniform.load(self.code, n)
        bits = raw.bits(node)
        t, output = 0, ''
        for k in range(1, 9):
            t, bits = sweep(t, bits)
            if k in (5, 8):
                output += bits[2]
        self.assertEqual(output, '01')
        self.assertEqual(uniform.replay(self.code, n), (raw.length[node], t, output))

    def test_different_program(self):
        code = uniform.compile_program('1'*25, '01'*312+'0')
        for n in (7, 625):
            self.assertEqual(uniform.replay(code, n).output, '1'+str((n % 625) % 2))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            uniform.compile_program('0'*24, '0'*625)
        with self.assertRaises(ValueError):
            uniform.compile_program('0'*25, 'x'*625)
        with self.assertRaises(ValueError):
            uniform.load(self.code, -1)
