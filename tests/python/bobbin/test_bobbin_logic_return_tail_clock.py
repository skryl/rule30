"""Independent replay of the two-arm terminal conditions."""

from itertools import product
from pathlib import Path
from shutil import which
import subprocess
from tempfile import TemporaryDirectory
import unittest

from research import REPO_ROOT
from research.bobbin.logic_return.bobbin_logic_return_tail_clock import (
    UNIT, candidates, fronts, permits, row, send, spell,
)


class Clock(unittest.TestCase):
    def test_normalization(self):
        for w in product(range(5), repeat=4):
            for d in range(5):
                t = tuple(map(int, spell(d, w)))
                for p in range(5):
                    self.assertEqual(send(p, t),
                                     ((p+d) % 5, tuple((p+i) % 5 for i in w)))

    def test_frontiers(self):
        paths = list(fronts())
        self.assertEqual([s for s, _ in paths], [
            '3213002004', '3213034241', '3213034243', '3213034440', '3213034444',
            '4034444132', '4034444133', '4034444444',
        ])
        for s, x in paths:
            a = UNIT*5
            for p in map(int, '3'+s):
                a = row(p, a)
            self.assertEqual(x, a)
            self.assertEqual(a.count('3') % 5, 0)
            self.assertGreater(len(a), len(UNIT))

    def test_two_live_branches(self):
        for m in range(4):
            self.assertEqual(list(candidates(m)), [])
        seeds = list(candidates(4))
        self.assertEqual(seeds, [(4, w) for w in
                                ('0121', '0122', '0211', '2121', '2211', '2244')])
        for d, w in seeds:
            t = spell(d, w)
            self.assertEqual([s for s, x in fronts() if s[0] == '4' and permits(t, s, x)],
                             ['4034444444'])


    def test_phase_one_reset(self):
        def escape(w):
            return send(0, tuple(map(int, row(1, w))))

        for letters in product('0124', repeat=3):
            w = ''.join(letters)
            original = escape(w)
            for _ in range(3):
                for _ in range(15):
                    w = row(4, w)
                self.assertEqual(escape(w), original)

    @unittest.skipUnless(which('g++'), 'requires C++17')
    def test_native_pair(self):
        src = REPO_ROOT / 'research' / 'bobbin' / 'logic_return' / 'tail_clock.cpp'
        with TemporaryDirectory() as tmp:
            runner = Path(tmp)/'clock'
            subprocess.run(['g++', '-std=c++17', '-O3', '-march=native', str(src),
                            '-o', str(runner)], check=True)
            result = subprocess.run([str(runner), '9', '16', '--return'], text=True,
                                    capture_output=True, check=True)
        lines = result.stdout.splitlines()
        self.assertEqual(len(lines), 2)
        self.assertIn('seeds 1 records 2', result.stderr)
        for line, index in zip(lines, [0, 5]):
            i, d, image, path, end = line.split()
            self.assertEqual((int(i), int(d), image), (index, 3, '341403423'))
            expected, _ = list(fronts())[index]
            t = tuple(map(int, spell(int(d), image)))
            y = '2'
            seen = ''
            for p in map(int, path):
                a = send(0, tuple(map(int, y))).ones
                b = send(0, t).ones
                self.assertNotEqual(a[:len(b)], b[:len(a)])
                q, t = send(p, t)
                y = row(p, y)
                seen += str(q)
            self.assertEqual(seen, expected)
            self.assertEqual(''.join(map(str, t)), end)
            self.assertTrue(y)
            self.assertEqual(y.count('3') % 5, 0)


if __name__ == '__main__':
    unittest.main()
