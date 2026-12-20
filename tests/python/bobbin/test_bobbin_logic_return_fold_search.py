from functools import lru_cache
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from research.bobbin.logic_return.bobbin_logic_return_fold import drive, sends_to, spell, sweep
from research.bobbin.logic_return.bobbin_logic_return_tail import JUMP
from research.bobbin.logic_return.bobbin_logic_return_tail_infer import FAMILY


def words(start, stop):
    for n in range(start, stop+1):
        for w in product('01234', repeat=n):
            yield ''.join(w)


def raw_solutions(key, paths, high, m, v):
    """All short representatives, checking raw phases and the last sweep."""
    @lru_cache(maxsize=None)
    def restores(p, b):
        return sends_to(p, b, p, b*5)

    for w in words(0, m):
        for q in range(5):
            c = spell(q, w)
            (p, u), (r, t) = [drive(x, c) for x in paths]
            outputs = sweep(0, u), sweep(0, t)
            if any(s != q or not z.startswith(w) for s, z in outputs):
                continue
            for z in words(1, v):
                b = spell(0, z)
                i, j = [((len(g)-len(w))//len(z)) for _, g in outputs]
                if i > high[0] or j > high[1]:
                    continue
                if outputs != (sweep(0, c+b*i), sweep(0, c+b*j)):
                    continue
                if restores(p, b) and restores(r, b):
                    yield f'hit {key} {q} {w or "-"} {i} {j} {z} {p} {r}'


@unittest.skipUnless(shutil.which('g++'), 'C++17 compiler unavailable')
class TestFoldSearch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.binary = str(Path(tmp.name)/'fold_search')
        cls.mobile = str(Path(tmp.name)/'fold_mobile')
        for source, binary in [('fold_search.cpp', cls.binary), ('fold_mobile.cpp', cls.mobile)]:
            subprocess.run(['g++', '-std=c++17', '-O2', str(FAMILY.with_name(source)),
                            '-o', binary], check=True)

    def search(self, m, v, jobs):
        return subprocess.run([self.binary, str(m), str(v)], text=True, input=jobs,
                              capture_output=True, check=True).stdout.splitlines()

    def test_solutions(self):
        # Two central paths with both empty and nonempty deposits. These
        # need not be pop pairs since the search checks only the middle.
        cases = [('one', (JUMP, JUMP), (4, 4)), ('two', ('1'+JUMP, JUMP+'1'), (3, 4)),
                 ('three', ('0', '444'), (0, 4))]
        jobs = ''.join(f'{k} {x} {y} {i} {j} - - - -\n' for k, (x, y), (i, j) in cases)
        hits = self.search(2, 2, jobs)[:-1]
        expected = [row for case in cases for row in raw_solutions(*case, 2, 2)]
        self.assertGreaterEqual(len(expected), 5)
        self.assertCountEqual(hits, expected)

    def test_complete_family(self):
        self.assertEqual(self.search(5, 5, FAMILY.read_text()), [
            'families 163 positive_returns 56 no_deposit 26 positive_literal_deposit 2 '
            'unit_pairs 161 hits 0'])

    def test_bounds(self):
        for m, v, job in ((21, 1, ''), (-1, 2, ''), (0, 0, ''), (1, 1, 'too short'),
                          (1, 3, 'bad 0 1 1 5 - - - -'), (0, 1, 'bad 10 95 1 2 - - - -')):
            with self.assertRaises(subprocess.CalledProcessError):
                self.search(m, v, job)

    def test_arbitrary_next(self):
        jobs = f'one {JUMP} {JUMP} - - - - - -\n'
        for z in ('1', '11', '14', '44'):
            b = spell(0, z)
            expected = []
            for w in words(0, 2):
                for q in range(5):
                    p, _ = drive(JUMP, spell(q, w))
                    if sends_to(p, b, p, b*5):
                        expected.append(f'hit one {q} {w or "-"}')
            report = subprocess.run([self.mobile, '2', z], text=True, input=jobs,
                                    capture_output=True, check=True).stdout.splitlines()
            self.assertCountEqual(report[:-1], expected)

    def test_mobile_family(self):
        out = subprocess.run([self.mobile, '4', '1'], text=True, input=FAMILY.read_text(),
                             capture_output=True, check=True).stdout.splitlines()
        self.assertEqual(len(out), 1)
        self.assertIn('prefixes 127303 ', out[0])
        self.assertTrue(out[0].endswith('hits 0'))
