from itertools import product
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_fold as fold


def mark(i, p, head, block, n, program):
    x, emitted = fold.sweep(p, head)
    q, _ = fold.sweep(p, head + block*(5*n) + program)
    y, _ = fold.sweep(q, emitted)
    return (x+i) % 5, y


class TestPressure(TestCase):
    def test_interleaved_marker(self):
        pieces = ('', '02', '3401', '422324', '33333')
        for u in ('313231323323', '230022', '030403', '33342012'):
            q, raw = fold.sweep(0, u)
            i = int(raw[0])
            z = fold.shifted(raw, -i)
            for p, h, c in product(range(5), pieces, pieces):
                m = mark(i, p, h, u, 0, c)
                for d in range(6):
                    self.assertEqual(m, mark(i, p, h+u*d, u, d % 3, c))
                    x, y = m
                    m = (x+q) % 5, (y+q+fold.shifted(z, x).count('3')) % 5

    @skipUnless(which('g++'), 'requires C++17')
    def test_four_divisions(self):
        source = Path(fold.__file__).with_name('pressure.cpp')
        with TemporaryDirectory() as tmp:
            binary = Path(tmp) / 'pressure'
            run(['g++', '-std=c++17', '-O3', '-march=native', str(source),
                 '-o', str(binary)], check=True)
            report = run([str(binary), '24', '49'], check=True, text=True,
                         capture_output=True).stdout.splitlines()
        self.assertEqual(report[:4], [
            'divisions 1 profiles 295 edges 42842',
            'divisions 2 profiles 185 edges 6021',
            'divisions 3 profiles 165 edges 3636',
            'divisions 4 profiles 165 edges 3037',
        ])
        self.assertEqual(report[-2:], ['capacity 1 profiles 160', 'capacity 2 profiles 5'])
        profiles = []
        q, z = fold.sweep(0, '313231323323')
        for i in range(5):
            t = z[i:] + fold.shifted(z[:i], q)
            profiles.append(str(q)+fold.shifted(t, -int(t[0])))
        self.assertEqual(sorted(profiles), [r.split()[1] for r in report[4:-2]])
        self.assertTrue(all('gaps 14' in r for r in report[4:-2]))
