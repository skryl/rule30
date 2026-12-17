import itertools
from pathlib import Path
import unittest

from research.general.mini.mini import (END, WIDTH, advance, entry, first_change, prepare, program,
                  realize, replay, witness)


class MiniTests(unittest.TestCase):
    def test_entries(self):
        for x, b, d in itertools.product((0, 1), repeat=3):
            e, f = list(replay(((b, d),), 2, x))
            self.assertEqual(e.incoming, d ^ (x & b))
            self.assertEqual(f.x, e.incoming)
            self.assertEqual(f.incoming, 1-f.x)

    def test_inverse(self):
        for w in ("000111", "10110110", "11001000"):
            records = program(w)
            for x in (0, 1):
                word = bytes((3,))
                for r in reversed(records + 3*(END,)):
                    word = entry(r, word)
                v = bytes((2, 3, 2+x)) + word[1:]
                self.assertEqual(prepare(records, len(records)+3, x)[0],
                                 advance(realize(v), 2))

    def test_header(self):
        a = program("001110")
        r, i = prepare(a, 12, 0)
        q, j = prepare(a, 12, 1)
        self.assertEqual(i, j)
        self.assertEqual(r ^ q, 1 << (i-2))

    def test_replacement(self):
        a = program("1011100111")
        for i in range(len(a)):
            b, d = a[i]
            c = a[:i]+((b, 1-d),)+a[i+1:]
            r, n = prepare(a, 11)
            q, _ = prepare(c, 11)
            t = 28*i+9
            self.assertEqual(advance(r, t) ^ advance(q, t), 1 << (n-16-WIDTH*i))

    def test_witness(self):
        patch, tile = witness()
        lean = Path(__file__).resolve().parents[3]/"Rule30"/"MiniWitness.lean"
        s = lean.read_text()
        self.assertIn("def patch : Nat := " + hex(patch), s)
        self.assertIn("def tile : Nat := " + hex(tile), s)

    def test_infinite(self):
        p = program("01111011")
        a = list(replay(p, 150))
        b = list(replay(p, 150, change=(3, 1-a[3].written)))
        self.assertEqual(a[:3], b[:3])
        for x, y in zip(a[4:], b[4:]):
            self.assertEqual(x.x, 1-y.x)
            self.assertEqual(x.written, 1-y.written)

    def test_first_change(self):
        a = list(first_change())
        self.assertEqual(a[0], (9, -25687, 0, 1))
        self.assertEqual(tuple(x[0] for x in a), (9, 17986, 18004, 18014))
        b = list(first_change(program("100111"), 0, 2))
        self.assertEqual([x[2:] for x in a], [x[2:] for x in b])
