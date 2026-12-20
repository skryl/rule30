from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_resonance_twice as twice


class TwiceTest(TestCase):
    def test_two_returns(self):
        history = list(twice.trace(8, 32))
        self.assertEqual(history[1], (1, 370, 114, 4, '3013024130'))
        self.assertEqual(history[7], (7, 623, 21, 4, '30130'))
        self.assertEqual(history[13], (13, 698, 10, 3, '30'))
        for i in range(7):
            self.assertEqual(history[14+3*i].highs, '1'*i+'4')

    def test_origin(self):
        self.assertEqual(twice.descendants('13024130'), (4, '3', '0130'))
        self.assertEqual(twice.descendants('130'), (3, '', '30'))

    def test_pin_branches(self):
        for n in range(16):
            bits = '101'*(n // 2) + '1'*(n % 2)
            history = list(twice.pin_trace(bits, 24))
            self.assertEqual(history[1][3:], (4, '2'*n+'3013024130'))
            self.assertEqual(history[7][3:], (4, '3'*n+'30130'))
            self.assertEqual(history[8][3:], twice.sweep((4+n)%5, '30130'))
            self.assertEqual(history[-1].width == 0, n % 5 in (1, 3, 4))

    def test_pin_installation(self):
        zero = twice.pins('000000')
        for i in range(6):
            one = twice.pins('0'*i + '1' + '0'*(5-i))
            self.assertEqual(len(one), len(zero))
            self.assertEqual([j for j, (x, y) in enumerate(zip(zero, one)) if x != y],
                             [5*i+1])
        with self.assertRaises(ValueError):
            twice.pins('10a10')

    def test_counterexample(self):
        history = list(twice.trace(13))
        self.assertEqual(history[-2], (20, 1398, 2, 0, ''))
        self.assertEqual(history[-1], (21, 1400, 0, 0, ''))
        target = list(twice.trace(6, 1))[1]
        self.assertNotIn(target[3:], [row[3:] for row in history])

    @skipUnless(which('g++'), 'requires C++17')
    def test_search(self):
        src = Path(twice.__file__).with_name('tail_quotient_shrink.cpp')
        with TemporaryDirectory() as tmp:
            exe = Path(tmp)/'shrink'
            run(['g++', '-std=c++17', '-O3', str(src), '-o', str(exe)], check=True)
            out = run([str(exe), '5', '87'], check=True, text=True, capture_output=True)
            self.assertEqual(out.stdout.splitlines()[-1],
                             'width 5 states 19525 zero 8496 one 3 two 0')
