import unittest
from itertools import product

from research.compass_bell.crest_tempo_field import compass_bell_crest_tempo_field as f
from research.general.orbits.orbits import EXE, sample


class FieldTest(unittest.TestCase):
    def test_raw(self):
        w = "001011010001"
        r = f.install(w)
        self.assertEqual((r.data, r.start, r.right), (w, 0, "0"))
        self.assertEqual(len(r.left), 67)
        self.assertEqual(r.left[:9][::-1], f.cells(9, 282))

    def test_rule(self):
        for x in range(1 << 10):
            if x % 8 == 4:
                continue
            data = f.cells(9, 282)+f.cells(11, x*2)
            _, result, _, _ = f.check(data)
            self.assertEqual((f.tick8(int(data[::-1], 2)) >> 1) & 1, result)

    def test_writes(self):
        for w in ("", "0", "1", "100101", "0100100111"):
            for n in (0, 4, 9):
                f.replay(w, 12, backend="python", pulse=n)

    @unittest.skipUnless(EXE.is_file(), "needs fast orbit tool")
    def test_long(self):
        r = f.replay("", 4000, pulse=2025)
        self.assertEqual((r.ones, r.active, r.vetoes), (2055, 3825, 3344))
        a = f.replay("0000001", 4000, pulse=2)
        self.assertEqual((a.ones, a.active, a.vetoes), (2040, 3811, 3307))

    def test_archive(self):
        row = f.install("101")
        n = 5
        for t in (0, 19):
            windows = [(8+16*n+t, 16*n+t-9-18*i, 1) for i in range(n)]
            results = set()
            for bits in product(range(2), repeat=n):
                changes = [(15+16*i, -2-2*i) for i, b in enumerate(bits) if b]
                _, values = sample(row, windows, flips=changes)
                results.add(tuple(values))
            self.assertEqual(len(results), 2**n)
