import unittest
from itertools import product

from research.general.grid_revisit import grid_revisit_majority_lookup as q
from research.general.grid_revisit import grid_revisit_majority_signed as s
from research.general.orbits.orbits import EXE


class LookupTest(unittest.TestCase):
    def test_disjoint(self):
        p, m = "ASO", 4
        commands = p+q.RECORD*m
        x = q.install(p, "000", "0000", "0000")
        self.assertEqual(len(x.data), 73+246*len(commands))
        self.assertEqual((x.left, x.right), ("0", "0"))
        positions = list(range(len(p)))
        positions += [len(p)+4*j+k for k in (0, 1) for j in range(m)]
        for j, i in enumerate(positions):
            a = "0"*j+"1"+"0"*(len(positions)-1-j)
            y = q.install(p, a[:3], a[3:7], a[7:])
            changed = [x.start+k for k, (b, c) in enumerate(zip(x.data, y.data)) if b != c]
            self.assertEqual(changed, [s.pin(commands, i)])
        with self.assertRaises(ValueError):
            q.install(p, "0", "0000", "0000")
        with self.assertRaises(ValueError):
            q.install(p, "000", "0000", "000")

    def check(self, p, bits, d, e, backend="auto"):
        x = q.install(p, bits, d, e)
        m = len(d)
        r, a = q.observe(x, len(p), m, backend=backend)
        i = list(s.expected(p, bits))[-1]//2
        self.assertEqual(a.index, i)
        self.assertEqual((a.tick, a.site), q.point(len(p), m, i))
        self.assertEqual(a.raw, int(d[i]))
        self.assertEqual(a.combined, int(d[i]) | int(e[i]))
        self.assertEqual(a.carry, a.combined)
        z, b = q.observe(x, len(p), m, backend=backend, flip_at=a.index)
        self.assertEqual(z, r)
        self.assertEqual(b.raw, int(d[i]))
        self.assertEqual(b.combined, (1-int(d[i])) | int(e[i]))
        self.assertEqual(b.carry, b.combined)
        self.assertEqual(b.carry == a.carry, e[i] == "1")

    def test_python(self):
        self.check("", "", "0", "0", backend="python")

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_all_states(self):
        for i in range(8):
            for d, e in product("01", repeat=2):
                j = i//2
                self.check("A"*7, "1"*i+"0"*(7-i),
                           "1"*j+d+"0"*(3-j), "0"*j+e+"1"*(3-j))
        self.check("AOOO", "1000", "01011", "11100")
        self.check("AAEOS", "11001", "10110", "00011")


if __name__ == "__main__":
    unittest.main()
