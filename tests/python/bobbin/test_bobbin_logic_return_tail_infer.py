"""Reference and native checks of the free passive-history search."""

from pathlib import Path
from shutil import which
import subprocess
from tempfile import TemporaryDirectory
import unittest

from research import REPO_ROOT
from research.bobbin.logic_return.bobbin_logic_return_tail import JUMP
from research.bobbin.logic_return.bobbin_logic_return_tail_direct import OUTPUT, START
from research.bobbin.logic_return.bobbin_logic_return_tail_infer import (
    Pair, pairs, solutions, symbols, undo, verify,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class Inference(unittest.TestCase):
    def test_fixture(self):
        rows = list(pairs())
        self.assertEqual(len(rows), 163)
        self.assertEqual(len({r.before for r in rows}), len(rows))
        for r in rows:
            verify(r)
        self.assertEqual(rows[112].before, START[1::-1])
        self.assertEqual(rows[112].after, OUTPUT[1::-1])

    def test_inverse(self):
        for r in pairs():
            for x in r.exits():
                e = symbols(x)
                w = symbols(r.unit)
                p, y = undo(e, w)
                self.assertEqual(drive(p, w), (e, y))

    @unittest.skipUnless(which('g++'), 'requires a C++17 compiler')
    def test_native(self):
        # Prefixes 00 and 11 both preserve a 2. The jump then maps it to
        # five twos. A terminal 2^k can therefore regenerate with 4k extras.
        h = ('00'+JUMP, '11'+JUMP)
        fixture = Pair('positive', (), (16, 16), tuple(s[-1]+s[:-1] for s in h), '', '')
        expected = set(solutions(fixture, 4))
        for k in range(5):
            self.assertIn((0, '1'*k, (h[0], 4*k), (h[1], 4*k)), expected)
        with TemporaryDirectory() as tmp:
            src = REPO_ROOT / 'research' / 'bobbin' / 'logic_return' / 'tail_infer.cpp'
            runner = Path(tmp)/'infer'
            subprocess.run(['g++', '-O3', '-std=c++17', '-march=native',
                            str(src), '-o', str(runner)], check=True)
            job = fixture.job()+'\n'+list(pairs())[112].job()+'\n'
            result = subprocess.run([str(runner), '4'], text=True, check=True,
                                    input=job, capture_output=True).stdout.splitlines()
        actual = set()
        for line in result:
            if line.startswith('hit '):
                _, label, r, w, x, a, y, b = line.split()
                self.assertEqual(label, 'positive')
                actual.add((int(r), w.replace('-', ''), (x, int(a)), (y, int(b))))
        self.assertEqual(actual, expected)
        self.assertTrue(result[-1].endswith('hits 0'))


if __name__ == '__main__':
    unittest.main()
