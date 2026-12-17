"""Public slot times, input probes and generated comparison heads."""
import unittest
from itertools import product

from research.compass_bell.crest_loom import compass_bell_crest_loom as s
from research.compass_bell.crest_fold.compass_bell_crest_fold import heads, MARK
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.general.orbits.orbits import EXE


class LoomTest(unittest.TestCase):
    def check(self, h, pairs):
        w = s.seed(h, pairs)
        n = len(pairs)
        self.assertEqual(s.shape(w), (h, n))
        self.assertEqual(len(w), 8*(h+n*s.stride(h)+1))
        records = s.script(w)
        self.assertLessEqual(8*len(records), 3*len(w))
        probes = list(s.layout(h, n))
        self.assertEqual(len(probes), n*h)
        raw = [records[i] for i, _, _ in probes]
        expected = [((m >> j) & 1, (q >> j) & 1)
                    for j in range(h) for m, q in pairs]
        self.assertEqual(raw, expected)
        marks = [i for i, (a, b) in enumerate(records) if a != b]
        self.assertEqual(bool(marks), any(m != q for m, q in pairs))
        command = s.source(w, 8*len(records)+40)
        self.assertEqual(command, 8*marks[0]+5 if marks else None)

    def test_layout(self):
        for h in range(5):
            self.check(h, [])
            for m, n in product(range(2**h), repeat=2):
                self.check(h, [(m, n)])
        for m, n, p, q in product(range(4), repeat=4):
            self.check(2, [(m, n), (p, q)])

    def test_addresses(self):
        for h in range(1, 7):
            pairs = [(0, 0), (2**h-1, 2**h-1)]
            base = s.script(s.seed(h, pairs))
            for j, (slot, a, b) in enumerate(s.layout(h, 2)):
                for component in (0, 1):
                    data = [list(p) for p in pairs]
                    data[j % 2][component] ^= 1 << (j//2)
                    changed = s.script(s.seed(h, data))
                    diff = [k for k, z in enumerate(changed) if base[k] != z]
                    self.assertEqual(diff, [slot])
                    self.assertLess(a, b)

    def test_second_mark(self):
        for h in range(1, 7):
            for j in range(h):
                for d in (0, 1):
                    p = 2**j
                    w = s.seed(h, [(p, 0), (p, 0) if d else (0, p)])
                    marks = [8*i+5 for i, (a, b) in enumerate(s.script(w)) if a != b]
                    self.assertEqual(len(marks), 2)
                    absolute = [i for i, (a, _) in enumerate(heads(w, marks[-1]+1))
                                if i % 8 == MARK and a == "1"]
                    self.assertEqual(absolute, marks)

    def test_clock(self):
        for i in range(128):
            self.assertTrue(1376 < s.tick(i+1)-s.tick(i) <= 8524)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs exact orbit tools")
    def test_physical(self):
        g = s.replay(1, [(1, 0)], diagnostic=True)
        self.assertEqual((g.command, g.first), (61, 311503))
        self.assertEqual(g.diagnostic, (311487, None))
