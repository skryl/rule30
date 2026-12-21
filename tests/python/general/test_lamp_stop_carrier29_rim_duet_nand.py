from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_nand as gates
from research.general.orbits.orbits import EXE


class DuetNand(TestCase):
    def test_encoding(self):
        code = gates.code("000")
        for i, j in enumerate((10, 12, 16)):
            other = gates.code("0"*i+"1"+"0"*(2-i))
            self.assertEqual([k for k, a in enumerate(code) if other[k] != a], [j])
        self.assertEqual(gates.plate(0), "001100")
        self.assertEqual(gates.plate(1), "001000")
        with self.assertRaises(ValueError):
            gates.code("1000")

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_pair(self):
        for abc, left, right in product(product("01", repeat=3), (0, 1), (0, 1)):
            bits = "".join(abc)
            with self.subTest(bits=bits, left=left, right=right):
                opts = dict(left_leg=left, right_leg=right)
                report = gates.observe(bits, extra="111001", right="100010011", **opts)
                gates.check(report, bits, **opts)
                if not (left or right):
                    self.assertEqual(report.next_high, int(bits[2] == "0" or bits[:2] == "11"))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_chain(self):
        ds = "111101"
        for abc in product("01", repeat=3):
            bits = "".join(abc)
            report = gates.observe(bits, ds)
            gates.check(report, bits, ds)
            for i in range(len(ds)):
                with self.subTest(bits=bits, edit=i):
                    changed = gates.observe(bits, ds, edit=i)
                    gates.check(changed, bits, ds, edit=i)
                    self.assertEqual(changed.results[:i+1], report.results[:i+1])
                    self.assertEqual(changed.results[i+1] != report.results[i+1],
                                     bool(report.results[i]))


if __name__ == "__main__":
    main()
