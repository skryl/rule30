from itertools import product
import unittest

from research.watch_head_canal.landing import watch_head_canal_landing as land


class LandingTests(unittest.TestCase):
    def test_eight(self):
        for p, b in product(("", "1", "1011", "001011"), "01"):
            self.assertEqual(sum(map(len, land.table(p))), 56+8*len(p))
            trace = list(land.eight(p, b, 2))
            self.assertEqual(trace[2], "0"*6+land.y(b)+"0000")
            self.assertEqual(trace[2][8], str(1-int(b)))
        trace = list(land.eight(land.P0, "0", 42))
        self.assertEqual(trace[30], "1"+"0"*9)
        self.assertEqual(trace[31:41], ["0"*k for k in range(9, -1, -1)])
        self.assertEqual(trace[41:], ["", ""])

    def test_sparse(self):
        for a, target in product(range(2), ("", "0", "1", "10", "11")):
            r = 3*(a+len(target))+2
            t = land.phase(a, target, r)
            self.assertLess(t, 2 << r)
            for u in ("", "0", "1", "01", "10", "11", "110"):
                row = land.frame((t+land.age(a, u)) % (2 << r))
                keys = (k for k in range(3*a+1, r+1) if k % 3)
                self.assertEqual(all(row >> (land.SPACE+land.tap(k)) & 1 for k in keys),
                                 target == u)
        with self.assertRaises(ValueError):
            land.gate("110", 0, 1, 0)

    @unittest.skipUnless(land.EXE.is_file(), "make orbit_fast")
    def test_physical(self):
        for backend, tail in product(("auto", "scalar"), ("", "0", "1")):
            calls, result = land.classify("110"+tail, 2, 1, backend)
            self.assertEqual(result, tail)
            self.assertEqual([c[1] for c in calls], [18, 18])
            self.assertEqual([c[3] for c in calls], [11893 if tail == "1" else None,
                                                    None if tail else 11893])
        self.assertEqual(land.gate("1101", 2, 1, False, flip=True)[2:], (1, None))

    @unittest.skipUnless(land.EXE.is_file(), "make orbit_fast")
    def test_generated(self):
        for app, tick, a, b in (("", 2, None, 3947), ("0", 514, None, None),
                                ("1", 770, 118205, None)):
            t, result = land.generated(app)
            self.assertEqual(t, tick)
            self.assertEqual([c[2] for c in result], [a, b])


if __name__ == "__main__":
    unittest.main()
