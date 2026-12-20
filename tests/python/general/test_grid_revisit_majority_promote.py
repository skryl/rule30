import unittest

from research.general.grid_revisit import grid_revisit_majority_promote as a
from research.general.grid_revisit import grid_revisit_majority_signed as s
from research.general.orbits.orbits import EXE


class PromoteTest(unittest.TestCase):
    def test_independent(self):
        p = "AAEOAOESSS"
        n = len(p)
        header = a.layout(p)
        self.assertEqual(header.pins, s.layout(p).pins+(a.fresh(n),))
        self.assertEqual(len(set(header.pins)), n+1)
        self.assertEqual(len(header.template), 263+246*n)
        x = header.load("0"*n, 0)
        self.assertEqual(x.start, -223-168*n)
        self.assertEqual(x.start+len(x.data)-1, s.center(n))
        self.assertEqual((x.left, x.right), ("0", "0"))
        for j, pin in enumerate(header.pins):
            bits = "0"*j+"1"+"0"*(n-j)
            y = header.load(bits[:-1], int(bits[-1]))
            self.assertEqual(y[pin], 1)
            changes = [x.start+i for i, (b, c) in enumerate(zip(x.data, y.data)) if b != c]
            self.assertEqual(changes, [pin])
        with self.assertRaises(ValueError):
            a.layout("J")
        with self.assertRaises(ValueError):
            header.load("", 1)
        with self.assertRaises(ValueError):
            header.load("0"*n, 2)

    def check(self, p, bits, v, backend="auto"):
        m = len(p)
        row = a.layout(p).load(bits, v)
        _, r = a.observe(row, m, backend=backend)
        n = list(s.expected(p, bits))[-1]
        self.assertEqual((r.before, r.after), (n, n+v))
        self.assertEqual(r.quotient, n//4)
        self.assertEqual((r.tick, r.marked_site), (168*(m+1)+24*(n//4), 24*(n//4)-44))
        self.assertEqual((r.high, r.low), (n//2 % 2, n % 2))
        self.assertEqual((r.sum_high, r.sum_low), ((n+v)//2 % 2, (n+v) % 2))
        self.assertEqual(r.carry, int(n % 4 == 3 and v))
        self.assertEqual(a.pos(r.quotient, 6)-r.tick, a.fresh(m))

    def test_python(self):
        self.check("", "", 1, "python")
        self.check("AO", "10", 1, "python")

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_all_low_digits(self):
        for v in (0, 1):
            for k in range(16):
                self.check("A"*15, "1"*k+"0"*(15-k), v)
            self.check("AAEOAOESSS", "1100100111", v)
            self.check("A"+"O"*15, "1"+"0"*15, v)
            self.check("A"+"O"*15, "0"*16, v)


if __name__ == "__main__":
    unittest.main()
