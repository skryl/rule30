"""Independent source checks for the common-history phase restriction."""
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_trio import (
    DIGITS, ENTER, UNIT,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive

U = tuple(map(int, UNIT))
BLOCK = U*5


def shape(w):
    """Does w agree with a whole number of units after one sweep?"""
    profile = send(0, w)
    n, remainder = divmod(len(profile.ones), 5)
    return not remainder and profile == send(0, U*n)


class InletTest(unittest.TestCase):
    def test_neutral_prefixes(self):
        valid = set()
        for x, y, z in product(range(5), repeat=3):
            row = BLOCK
            for p in (0, x, y, z):
                q, row = send(p, row)
                if p != q:
                    break
                self.assertFalse(shape(row))
            else:
                if send(0, row).write == 0:
                    valid.add(f'0{x}{y}')
        self.assertEqual(valid, {'021', '022', '024', '030', '032', '043', '044'})
        for d in range(5):
            lanes = {r for r in range(5)
                     if (send(0, U*r).write+d) % 5 in (2, 3, 4)}
            self.assertEqual(len(lanes), 3)
            self.assertEqual(lanes == set(DIGITS), d == 1)

    def test_actual_quotients(self):
        for r, path in zip(DIGITS, ENTER):
            p = tuple(map(int, path))
            self.assertEqual(p[1], (send(0, U*r).write+1) % 5)
            self.assertEqual(drive(p, BLOCK), (p, (2,)))
            for x in (0, 1, 7):
                self.assertEqual(drive(p, U*(5*x+r))[1], (2,)*x)

    def test_capture(self):
        for d in (0, 1, 2, 4):
            q, row = send(4, (d,))
            self.assertEqual(q, 4)
            self.assertTrue(row)
            self.assertNotIn(3, row)
            self.assertNotIn(4, send(0, (d,)).ones)
        self.assertNotEqual(send(0, U).write, 0)
        self.assertIn(4, send(0, U*2).ones)

    @unittest.skipUnless(shutil.which('g++'), 'requires g++')
    def test_native(self):
        src = Path(__file__).resolve().parents[3] / 'research/bobbin/logic_return'
        with tempfile.TemporaryDirectory() as build:
            exe = Path(build) / 'inlet'
            subprocess.run(['g++', '-std=c++17', '-O3', src/'product_inlet.cpp',
                            '-o', exe], check=True)
            lines = subprocess.check_output([exe, '8'], text=True).splitlines()
        self.assertEqual(lines[0], 'neutral 90216 prefixes 14 16 9')
        self.assertEqual(lines[1:], [
            f'mass {m} matched {matches} remaining 0'
            for m, matches in enumerate([0]*7+[19, 241])])


if __name__ == '__main__':
    unittest.main()
