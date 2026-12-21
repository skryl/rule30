from dataclasses import replace
from itertools import product
from random import Random
from unittest import TestCase, skipUnless

from research.general.complexity import addressed, binary, patch
from research.general.orbits.orbits import EXE


class PatchTest(TestCase):
    def test_large(self):
        rng = Random(30)
        for source in (addressed.high([1], [[("NAND", 0, 0)]]*47, 0),
                       addressed.low("x", [("exists", str(j)) for j in range(47)])):
            cmds = binary.compile_table(source)
            row = patch.Patch(cmds)
            n, cap = cmds.size, 1 << row.length
            end = 36+(n+1)*9586
            spots = [0, 1, 2, n//2-1, n//2, n-1, n]+[rng.randrange(n) for _ in range(80)]
            for j in spots:
                word = patch.finger.BLOCKS[cmds.at(j) if j < n else 0]
                for r in (0, 6554, 6555, 6556, 9585, rng.randrange(9586)):
                    self.assertEqual(row.at(36+9586*j+r), int(word[r]))
            for i, b in enumerate(patch.finger.START):
                self.assertEqual(row.at(i), int(b))
            for i in [end, end+1, cap-1]:
                self.assertEqual(row.at(i), 0)
            self.assertRaises(IndexError, row.at, -1)
            self.assertRaises(IndexError, row.at, cap)

    def test_width_zero(self):
        for low, c in product((False, True), (0, 1)):
            row = patch.Patch(binary.Bits(low, (), (c,)))
            raw = patch.finger.install(str(c)+"0")
            for j in (0, 35, 36, 6590, 6591, 6592, 16177, 19207, 19208, 32767):
                self.assertEqual(row.at(j), raw[-j])

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_full_tables(self):
        for low in (False, True):
            # A single command bit changes 0000 to 0100. Five zeros
            # (including the terminator) return label 2 to itself.
            cmds = binary.Bits(low, (((0, 1),), ((0, 1), (2, 3))), (0,)*4)
            table = patch.Patch(cmds).tables()
            self.assertEqual(patch.evaluate(table), 1)
            source = patch.finger.install("00000")
            self.assertEqual("".join(map(str, table.stream())),
                             source.data[::-1].ljust(table.size, "0"))
            self.assertEqual(patch.run(table)[1:], (33912, -14053, 1))
            out = (0, 0, 1, 0) if low else (0, 1, 0, 0)
            other = patch.Patch(replace(cmds, output=out)).tables()
            self.assertEqual(patch.evaluate(other), 0)
            self.assertEqual(patch.run(other)[1:], (33912, -14053, 0))
            self.assertEqual(patch.evaluate(replace(table, output=(1,)*len(table.output))), 0)

    def test_missing_fields(self):
        short = binary.Bits(True, (), (0,))
        self.assertEqual(patch.evaluate(short), 0)
        self.assertRaises(ValueError, patch.run, short)
