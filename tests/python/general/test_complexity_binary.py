from itertools import product
from unittest import TestCase, skipUnless

from research.general.complexity import addressed, binary
from research.general.orbits.orbits import EXE


class BinaryTest(TestCase):
    def test_octets(self):
        # The new numbering of the five states fixes the starting state.
        names = (0, 3, 2, 4, 1)
        for c, field in binary.OCTET.items():
            for i, start in enumerate(names):
                s = start
                for b in field:
                    s = binary.finger.UPDATE[int(b)][s]
                self.assertEqual(s, names[addressed.b.act(addressed.b.BLOCKS[c], i)[0]])

    def test_addresses(self):
        for low, last in product((True, False), (1, 2, 3, 17)):
            def layer(n):
                return tuple(tuple((3*i+j+1) % 4 for j in range(n)) for i in range(4))
            q = addressed.Tables(low, 1, "IABC", (layer(13), layer(last)))
            a = binary.compile_table(q)
            pad = 1 << (last-1).bit_length()
            self.assertEqual(a.size, 16*pad*8)
            for i, j in product(range(16), range(pad)):
                c = q.at(i*last+j) if i < 13 and j < last else "I"
                start = (i*pad+j)*8
                self.assertEqual("".join(str(a.at(start+u)) for u in range(8)), binary.OCTET[c])
            if low:
                self.assertRaises(ValueError, a.dynamic)
            else:
                self.assertEqual(a.product(), a.dynamic())

    def test_shared_wires(self):
        layers = [[("NAND", 0, 1), ("OR", 0, 1)], [("AND", 1, 0), ("NOR", 1, 0)]]
        for a, b in product((0, 1), repeat=2):
            tables = binary.compile_table(addressed.high([a, b], layers, 0))
            self.assertEqual(tables.size, 2**13)
            self.assertEqual(tables.dynamic(), 2-(a ^ b))
            self.assertEqual(tables.product(), tables.dynamic())
        deep = binary.compile_table(addressed.high([1], [[("NAND", 0, 0)]]*101, 0))
        self.assertEqual(deep.size, 2**409)
        self.assertEqual(deep.dynamic(), 2)
        self.assertLess(sum(map(len, deep.layers)), 10000)

    def test_choices(self):
        for expression, moves, ans in [
                ("0", [], 0), ("1", [], 1), ("~x", [], 1),
                ("x", [("all", "x")], 0), ("x", [("exists", "x")], 1),
                ("x", [("exists", "x"), ("all", "x")], 0)]:
            for compact in (True, False):
                m = binary.compile_table(addressed.low(expression, moves, compact))
                self.assertEqual(m.product(), 2-ans)

    def test_invalid(self):
        self.assertRaises(ValueError, binary.Bits, True, (((1, 0),),), (0,))
        self.assertRaises(ValueError, binary.Bits, False, (), (2,))
        b = binary.Bits(False, (), (1,))
        self.assertRaises(IndexError, b.at, 1)
        self.assertRaises(IndexError, b.at, -1)
        self.assertEqual(b.at(0), 1)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_timed(self):
        for ans in (0, 1):
            m = binary.compile_table(addressed.high([ans], [], 0))
            self.assertEqual(m.timed()[1:], (223752, -92621, ans))

    @skipUnless(EXE.is_file() and binary.alarm.PIN.is_file(), "build orbit_fast hidden_tile_pin")
    def test_stationary(self):
        for ans in (0, 1):
            m = binary.compile_table(addressed.high([ans], [], 0))
            self.assertEqual(m.watch()[1], binary.alarm.layout(m.size).cutoff-48 if ans else None)
