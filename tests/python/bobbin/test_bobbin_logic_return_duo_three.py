from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_cycler_twin_duo as duo


class TestDuoThree(TestCase):
    @skipUnless(which('g++'), 'requires C++17')
    def test_check(self):
        src = Path(duo.__file__).with_name('duo_three.cpp')
        with TemporaryDirectory() as tmp:
            exe = Path(tmp) / 'duo-three'
            run(['g++', '-O3', '-std=c++17', '-march=native', str(src), '-o', str(exe)],
                check=True)
            lanes = run([str(exe), '--lanes'], capture_output=True, check=True, text=True)
            result = run([str(exe)], capture_output=True, check=True, text=True)
        rows = [tuple(map(int, s.split())) for s in lanes.stdout.splitlines()]
        expected = []
        for k in range(25):
            for x in range(5):
                p, q = str(k % 5), str(k // 5)
                (i, j), out = duo.block(p + q, str(x))
                mass = len(duo.sweep(0, out)[1])
                expected.append((k, x, int(i) + 5*int(j), mass))
        self.assertEqual(rows, expected)
        self.assertEqual(result.stdout.splitlines(), [
            'boards 9765625 edges 48828125 tight 842450',
            'starts 835365 max-reached 20 rotations 0',
        ])
