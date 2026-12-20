"""Recurrent two-register block, plus a raw read of both completed counts."""
from itertools import product
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_wings as wings
from research.bobbin.logic_return.bobbin_logic_return_fold import drive


class TestWings(TestCase):
    def test_halves(self):
        for n in (0, 1, 4, 27, 100):
            self.assertEqual(drive('122', wings.left(n)), ('420', wings.right(n+3)))
            self.assertEqual(drive('420', wings.right(n)), ('122', wings.left(n)))

    def test_multiple_periods(self):
        start = wings.left(2)+wings.right(7)
        for k in (0, 1, 10, 43):
            self.assertEqual(drive(wings.H*k, start),
                             (wings.H*k, wings.left(2+3*k)+wings.right(7+3*k)))

    def test_bijection(self):
        pairs = set()
        for i, j in product(range(5), repeat=2):
            a, q, z = wings.address(i, j)
            pairs.add((a, q))
            self.assertEqual((a, q), ((j+1) % 5, (i+3+(j >= 2)) % 5))
            self.assertEqual(wings.address(i+50, j+25), (a, q, z))
        self.assertEqual(len(pairs), 25)

    def test_installed_release(self):
        flags = '0011010100010100010100010'
        self.assertEqual(drive(wings.H*3+'1221', wings.clock(3, flags)),
                         (wings.EXIT*3+'2213', wings.stage(flags)))

    def test_raw(self):
        for k, m, n in ((0, 1, 4), (1, 1, 4), (3, 1, 4)):
            i, t, w = wings.verify(k, m, n)
            self.assertEqual(i, 6*k+8)
            if k == 3:
                self.assertEqual((t, w[-5:]), (2284930, '00100'))
        wings.verify(1, 4, 6, '10'*12+'1')

    def test_bad_parameters(self):
        with self.assertRaises(ValueError):
            wings.stage('XX')
        with self.assertRaises(ValueError):
            wings.tape(-1, 4, 6)

    @skipUnless(which('g++'), 'requires C++17')
    def test_clocks(self):
        source = Path(__file__).resolve().parents[3] / 'research/bobbin/logic_return/wings_clock.cpp'
        with TemporaryDirectory() as directory:
            runner = Path(directory) / 'clocks'
            run(['g++', '-O3', '-std=c++17', str(source), '-o', str(runner)], check=True)
            result = run([str(runner)], text=True, capture_output=True, check=True)
        self.assertEqual(result.stdout.splitlines(), [
            'anchors 15625 exact 14915 growing 708 repeats 2 longest 1476279',
            'start 122420 exact_reachable 5 layered_reachable 67 exact_clock 0 growing_clock 0',
            'nonconstant starts with exact clock 30 with productive clock 0',
            '122420 -> 401414 core 42 left 0 right 0',
            '401414 -> 420122 core 107 left 3 right 0',
            '420122 -> 414401 core 35 left 0 right 0',
            '414401 -> 122420 core 117 left 3 right 0',
        ])
