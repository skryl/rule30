"""Same-ray literal X rewrites and three-bit conditional counting in ordinary Rule 30."""

import itertools
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle, spindle_revisit as r


def expected(a, c, n, edit=None):
    for k in range(n):
        block, pin = r.initial(a, c).data, 1-c
        c ^= int(edit == (k, "control"))
        answer = a ^ (1-c)
        a = answer ^ int(edit == (k, "answer"))
        yield r.Visit(block, pin, spindle.letters(str(c)), answer, r.initial(a, c).data)


def counting(v, c, n, edit=None):
    yield r.counter(v, c).data
    for k in range(n):
        c ^= int(edit == (k, "control"))
        v ^= 4*int(edit == (k, "high"))
        v = (v+c) % 8
        yield r.counter(v, c).data


class Revisit(unittest.TestCase):
    def test_scalar(self):
        for f, g, pin in [(r.replay, expected, "answer"), (r.count, counting, "control")]:
            args = (1, 0, 2)
            _, got = f(*args, backend="python", edit=(1, pin))
            self.assertEqual(got, list(g(*args, edit=(1, pin))))

    def test_disjoint(self):
        for f, size, support in ((r.initial, 2, {6, 7, 21}), (r.counter, 8, {0, 1, 8, 9, 19})):
            base = f(0, 0)
            changed = set()
            for v, c in itertools.product(range(size), range(2)):
                row = f(v, c)
                self.assertEqual((row.start, row.left, row.right), (0, "0", base.right))
                changed.update(i for i, (s, t) in enumerate(zip(row.data, base.data)) if s != t)
                if size == 8:
                    self.assertEqual(r.decode(row.data), v)
                    self.assertEqual(row.data[2:10][::-1], spindle.letters(str(v & 1)))
            self.assertEqual(changed, support)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_all_rewrites(self):
        for a, c in itertools.product(range(2), repeat=2):
            for edit in (None, (0, "answer"), (3, "control"), (4, "answer")):
                _, got = r.replay(a, c, 7, edit=edit)
                self.assertEqual(got, list(expected(a, c, 7, edit)))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_all_counts(self):
        for v, c in itertools.product(range(8), range(2)):
            for edit in (None, (2, "control"), (4, "high")):
                _, got = r.count(v, c, 10, edit=edit)
                self.assertEqual(got, list(counting(v, c, 10, edit)))
                if edit is None:
                    self.assertEqual([r.decode(row) for row in got], [(v+c*k) % 8 for k in range(11)])

    def test_malformed(self):
        for fn, args in ((r.replay, (2, 0, 2)), (r.count, (8, 0, 2)), (r.count, (7, 2, 1)),
                         (r.replay, (0, 1, 0)), (r.decode, ("000000000000",))):
            with self.assertRaises(ValueError):
                fn(*args)
        for fn, edit in ((r.replay, (1, "high")), (r.count, (-1, "control")), (r.count, (3, "high"))):
            with self.assertRaises(ValueError):
                fn(0, 0, 3, edit=edit)
