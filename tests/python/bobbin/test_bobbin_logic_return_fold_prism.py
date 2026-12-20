from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from research.bobbin.logic_return.bobbin_logic_return_fold import shifted, sweep
from research.bobbin.logic_return.bobbin_logic_return_tail_infer import FAMILY


class TestPrism(unittest.TestCase):
    def test_relative_offsets(self):
        # Compare the shift carried in both pair graphs with raw adjacent
        # words, including repeated active units and nontrivial cursor drift.
        for u, m, v in product(['03', '030403', '0133000'], ['4', '31', '40403'], ['2', '10']):
            r, b = sweep(0, u)
            q, a = sweep(0, m)
            z, y = sweep(0, v)
            self.assertEqual(z, 0)
            for p in range(5):
                t, left = sweep(p, u*5)
                s, middle = sweep(t, m)
                h, right = sweep(s, v)
                self.assertEqual((t, h), (p, s))
                c = int(middle[0])
                self.assertEqual(middle, shifted(a, c-int(a[0])))
                i = (c+int(b[0])-int(a[0])) % 5
                j = (c+int(y[0])-int(a[0])+q) % 5
                self.assertEqual(left, ''.join(shifted(b, i-int(b[0])+k*r) for k in range(5)))
                self.assertEqual(right, shifted(y, j-int(y[0])))

    def test_boundary(self):
        for m, v, n in product(['4', '32', '33311'], ['2', '001', '14'], range(5)):
            q, a = sweep(0, m)
            z, y = sweep(0, v)
            self.assertEqual(z, 0)
            self.assertEqual(sweep(0, m+v*n), (q, a+shifted(y, q)*n))
            self.assertEqual(sweep(0, v*5), (0, y*5))


@unittest.skipUnless(shutil.which('g++'), 'C++17 compiler unavailable')
class TestPrismNative(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.binary = str(Path(tmp.name)/'fold_prism')
        subprocess.run(['g++', '-std=c++17', '-O2', str(FAMILY.with_name('fold_prism.cpp')),
                        '-o', cls.binary], check=True)

    def scan(self, *args):
        return subprocess.run([self.binary, *map(str, args)], check=True, capture_output=True,
                              text=True).stdout.splitlines()

    def test_positive_control(self):
        report = self.scan(25, 4, '--control')
        self.assertEqual(report, [
            'active states 71972 live 14879 boundaries 149',
            'paired 515 forward 179 both 157',
            'self intersection 1',
        ])

    def test_no_joint(self):
        self.assertEqual(self.scan(25, 4), [
            'active states 71972 live 14879 boundaries 149',
            'passive states 126171 live 0 boundaries 0',
            'paired 0 forward 0 both 0',
            'possible connection 0',
        ])

    def test_bad_input(self):
        for args in ((25, 0), (0, 2), (10, 4, 'wrong')):
            with self.assertRaises(subprocess.CalledProcessError):
                self.scan(*args)
