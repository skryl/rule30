import os
import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.radix_triple_cube.double_tape_pent_radix_triple_cube import CUBE, SITES, install, quiet, replay
from research.general.orbits.orbits import EXE


class InputTests(unittest.TestCase):
    def test_validation(self):
        for s in ("", "1", "12", "01a", "0100"):
            with self.assertRaises(ValueError):
                install(s)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class GateTests(unittest.TestCase):
    def test_support(self):
        self.assertEqual(install("11"), quiet("auto"))
        for sites in (SITES, CUBE):
            base = install("0"*len(sites))
            for ds in product("01", repeat=len(sites)):
                v = install("".join(ds))
                self.assertEqual(base.start, v.start)
                self.assertEqual(len(base.data), len(v.data))
                diffs = [v.start+n for n, (a, b) in enumerate(zip(v.data, base.data)) if a != b]
                self.assertEqual(diffs, [z for z, d in zip(sites, ds) if d == "1"])

    def test_natural(self):
        for h, j in product((0, 1), repeat=2):
            r = replay(f"{h}{j}")
            a, b, c = map(int, r.writes[:3])
            self.assertEqual((a ^ b, 1-b, c), (h, j, h & j))
            self.assertEqual(r.commands[5::2], str(c)*3 + "0")
            self.assertEqual(r.packets[3], f"{c}0{c}")

    @unittest.skipUnless(os.getenv("RADIX_CUBE_FULL") == "1", "set RADIX_CUBE_FULL=1")
    def test_dates(self):
        for n in (2, 3):
            values = set()
            for ds in product((0, 1), repeat=n):
                h, j = ds[:2]
                a = h ^ (1-j if n == 2 else ds[2])
                b = 1-j if n == 2 else j ^ (1-ds[2])
                c = h & j if n == 2 else (h ^ ds[2]) & (j ^ ds[2])
                r = replay("".join(map(str, ds)), scan=True)
                values.add(r.commands[:3])
                self.assertEqual(r.writes[:3], f"{a}{b}{c}")
                self.assertEqual(r.commands[5:10:2], str(c)*3)
                dates = (149334,) if b else (() if a else (10260, 79797, 149334))
                self.assertEqual(r.starts, dates)
            self.assertEqual(len(values), 2**n)


if __name__ == "__main__":
    unittest.main()
