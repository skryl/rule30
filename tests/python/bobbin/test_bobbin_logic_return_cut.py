"""Check the free-cut graph and replay the two unusual pressure states."""
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from research.bobbin.logic_return.bobbin_logic_return_fold import sweep


class TestCut(TestCase):
    @skipUnless(which('g++'), 'requires C++17')
    def test_graph(self):
        source = Path(__file__).resolve().parents[3] / 'research/bobbin/logic_return/cut.cpp'
        with TemporaryDirectory() as directory:
            runner = Path(directory) / 'cut'
            run(['g++', '-std=c++17', '-O3', str(source), '-o', str(runner)], check=True)
            result = run([str(runner)], text=True, capture_output=True, check=True)
        self.assertEqual(result.stdout.splitlines(), [
            'exception 4 30330012 0',
            'exception 3 30330012 4',
            'roots 1855500 next 502 links 0 pressure_bound 2',
            'visits 3879624 safe 25090 outside 1842418 loops 0 reaches 5002',
            'neutral_depth 9 width 55',
        ])

    def test_second_event(self):
        for first, p, cut, expected, rest in [
            ('00144', 1, 13, 4, 0),
            ('22231', 0, 16, 3, 4),
        ]:
            word = ''.join(str((int(c)-j) % 5) for j in range(5) for c in first)
            for copies in range(6):
                q, part = p, word*copies + word[:cut]
                for _ in range(5):
                    q, part = sweep(q, part)
                unit = '30330012'
                self.assertEqual((q, part), (expected, unit*(copies + (rest == 0)) + unit[:rest]))

    def test_two_low_digits(self):
        for n in range(125):
            a, b = n % 5, (n//5) % 5
            p, w = sweep(0, '32'*n)
            self.assertEqual((p, w), (a, '23401'*(n//5) + '23401'[:a]))
            self.assertEqual(sweep(p, w)[0], (a+b+(a >= 2)) % 5)
