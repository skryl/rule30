"""Check the simultaneous cursor test against direct source sweeps."""

from itertools import product
from pathlib import Path
from shutil import which
import subprocess
from tempfile import TemporaryDirectory
import unittest

from research import REPO_ROOT
from research.bobbin.logic_return.bobbin_logic_return_tail_meet import phases, rotate
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def act(clock, w):
    p = int(clock[0])
    inp = tuple((v+p) % 5 for v in w)
    return str(p+1)+''.join(map(str, drive(tuple(map(int, clock[1:])), inp)[0]))


@unittest.skipUnless(which('g++'), 'requires a C++17 compiler')
class Meet(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.exe = Path(tmp.name)/'meet'
        src = REPO_ROOT/'research/bobbin/logic_return/tail_meet.cpp'
        subprocess.run(['g++', '-std=c++17', '-O2', str(src), '-o', str(cls.exe)], check=True)

    def search(self, pairs, mode, mass, width):
        data = ''.join(f'{a} {b}\n' for a, b in pairs)
        return subprocess.run(
            [str(self.exe), mode, str(mass), str(width)], text=True,
            input=data, capture_output=True, check=True,
        ).stdout.splitlines()

    def test_direct(self):
        seed = (1, 3, 2, 0, 0)
        clocks = ('112011', '212211', '312230')
        pairs = [(x, act(x, seed)) for x in clocks]
        for mode, indices in [('scale', (0, 2)), ('strip', (0, 1, 2))]:
            expected = []
            partial = 0
            for n in range(6):
                for w in product(range(5), repeat=n):
                    trials = [(act(pairs[i][0], w), pairs[i][1]) for i in indices]
                    if all(a[:3] == b[:3] for a, b in trials):
                        partial += 1
                    if all(a == b for a, b in trials):
                        word = ''.join(map(str, w)) or '-'
                        expected.append(f'hit {n} {word}')
            self.assertIn('hit 5 13200', expected)
            got = self.search(pairs, mode, 5, 2)
            self.assertEqual(sorted(got[:-1]), sorted(expected))
            self.assertEqual(got[-1], f'mass 5 matches {partial} hits {len(expected)}')

    def test_clocks(self):
        for mode in ['strip', 'scale']:
            self.assertEqual(self.search(phases(mode), mode, 12, 6)[-1].split()[-2:],
                             ['hits', '0'])

    def test_empty(self):
        pairs = [(x, act(x, ())) for x in ('100', '201', '302')]
        self.assertEqual(self.search(pairs, 'strip', 0, 2),
                         ['hit 0 -', 'mass 0 matches 1 hits 1'])

    def test_pair(self):
        for phase in ('middle', 'last'):
            pairs = rotate(phase)
            self.assertEqual(len(pairs), 2)
            self.assertEqual({len(w) for p in pairs for w in p}, {32})
            self.assertEqual(self.search(pairs, 'pair', 12, 5)[-1].split()[-2:],
                             ['hits', '0'])
        seed = (3, 0, 4, 1)
        pairs = [(w, act(w, seed)) for w in ('00011', '22040')]
        self.assertIn('hit 4 3041', self.search(pairs, 'pair', 4, 3))

    def test_bad_input(self):
        with self.assertRaises(subprocess.CalledProcessError):
            self.search([('012', '234')]*3, 'scale', 2, 2)
