"""Replay higher arithmetic changes reached by neighboring logical inputs."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase

from tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_operand import (
    bit, chain, trace,
)


class ReachTest(TestCase):
    def test_same_pair_five_digits(self):
        src = Path(chain.__file__).with_name('epoch_switch_prefix.cpp')
        with TemporaryDirectory() as tmp:
            exe = Path(tmp)/'prefix'
            run(['g++', '-std=c++17', '-O3', str(src), '-o', str(exe)], check=True)
            base, = trace(exe, [(19, 62+64*69)])
            runs = trace(exe, [(base[48+64*n], 14+64*68) for n in (0, 1)])
        a, b = [words[14::64] for words in runs]
        self.assertEqual(a, base[62::64][:-1])
        self.assertEqual(b, base[62::64][1:])
        self.assertEqual((runs[0][0] ^ runs[1][0]) % (1 << 14), 1 << 13)
        for m, (ray, k) in enumerate(((14, 1), (18, 3), (21, 2), (22, 1), (25, 1)), 1):
            period = 1 << m

            def amount(n):
                q, low = divmod(n, period)
                return q+bit(a[low] ^ a[0], ray)

            for lap in range(3):
                t = k+lap*period
                self.assertEqual(bit(a[t], ray), bit(b[t], ray))
                self.assertEqual(bit(a[t], ray), bit(a[t+1], ray))
                self.assertNotEqual(bit(b[t], ray), bit(b[t+1], ray))
                self.assertEqual(amount(t), amount(k)+lap)
                self.assertEqual(amount(t), amount(t+1))
                self.assertNotEqual(amount(t+1), amount(t+2))
