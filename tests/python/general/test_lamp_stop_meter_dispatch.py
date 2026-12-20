import unittest
from itertools import product

from research.general.lamp_stop import meter_dispatch as d
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class Dispatch(unittest.TestCase):
    def test_ports(self):
        for k in range(2):
            base, b, a, both = (d.install(s*2, t*2, ("10+", "11-"))
                                for s, t in product("01", repeat=2))
            end = 20+952*(k+1)
            for w, left, right in ((base, 0, 0), (a, 1, 0), (b, 0, 1), (both, 1, 1)):
                self.assertEqual((w[end-64], w[end-69]), (left, right))
            for j in range(end-951, end+1):
                self.assertTrue(a[j] == base[j] or b[j] == base[j])
                self.assertEqual(base[j] ^ a[j] ^ b[j], both[j])

    def test_dormant(self):
        for p, q in (("0", "0"), ("0", "1"), ("1", "0")):
            self.assertIsNone(d.verify(p, q, ("",), backend="python")[1])
            self.assertEqual(d.verify(p, q, ("",), backend="python", fire=0)[1],
                             (172, 1))
        self.assertEqual(d.verify("1", "1", ("",), backend="python", divert=True)[1],
                         (192, 0))

    def test_bounds(self):
        for args in (("0", "00", ("",)), ("0", "0", ("01",)),
                     ("00", "00", ("01+", "")), ("", "0", ())):
            with self.assertRaises(ValueError):
                d.install(*args)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for exhaustive request pairs")
    def test_pairs(self):
        for p in words(3):
            for q in words(3):
                if not p or len(p) != len(q):
                    continue
                _, actual, _ = d.verify(p, q, ("",)*len(p))
                pos = next((i for i in range(len(p)) if p[i] == q[i] == "1"), None)
                self.assertEqual(actual, None if pos is None else (172+240*pos, 1))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the arithmetic program")
    def test_program(self):
        ops = ("10+",)*4
        self.assertEqual(d.verify("1011", "0101", ops)[1:], ((6292, 1), None))
        self.assertEqual(d.verify("1011", "0101", ops, divert=True)[1:],
                         ((6432, 0), (12, 3759)))
        self.assertEqual(d.verify("1010", "0101", ops, fire=3)[1:],
                         ((6292, 1), (8, 3762)))
        self.assertEqual(d.verify("1011", "0101", ops, carry=1)[1:],
                         ((6342, 0), (1230, 3152)))
        for k in range(3):
            d.verify("0001", "0111", ("00.10+", "11-11.", "01+00-", "00.10."), carry=k)


if __name__ == "__main__":
    unittest.main()
