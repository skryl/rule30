from itertools import product
from unittest import TestCase, skipUnless

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_tally as tally
from research.general.orbits.orbits import EXE


class PrimeTally(TestCase):
    def test_reused_computation(self):
        program = tally.compile_terms((("x & ~y", 3), ("(x | y) & z", 4), ("~z | y", 2)))
        for x, y, z in product((False, True), repeat=3):
            expected = 3*(x and not y)+4*((x or y) and z)+2*(not z or y)
            ops = program.opcodes(dict(x=x, y=y, z=z))
            self.assertEqual(tally.weight.execute(ops), (2, expected, [str(int(expected > 0))]))

    def test_pin_cells(self):
        program = tally.compile_terms((("~x", 2), ("x", 1)))
        lo, hi = [program.row(dict(x=b)) for b in (0, 1)]
        self.assertEqual(len(lo.data), program.width)
        offset, expected = 36, []
        for a, b in zip(program.opcodes(dict(x=0)), program.opcodes(dict(x=1)), strict=True):
            if a != b:
                expected.append(offset+6555)
            offset += tally.weight.TABLE[a][2]
        actual = [i for i, (a, b) in enumerate(zip(lo.data[::-1], hi.data[::-1], strict=True))
                  if a != b]
        self.assertEqual(expected, actual)
        self.assertTrue(actual)
        self.assertTrue(all(lo[-i] == 0 and hi[-i] == 1 for i in actual))

    def test_weights(self):
        with self.assertRaises(ValueError):
            tally.compile_terms((("x", -1),))
        with self.assertRaises(ValueError):
            tally.compile_terms((("x", 1),)).row(dict(x=3))
        with self.assertRaises(ValueError):
            tally.compile_terms(()).window(1)

    @skipUnless(EXE.is_file(), "compile orbit_fast to replay full instructions")
    def test_one_physical_run(self):
        self.assertEqual(tally.compile_terms(()).replay({})[1], "0")
        program = tally.compile_terms((("~x", 2), ("~y", 3)))
        for x, y in product((0, 1), repeat=2):
            count = 2*(1-x)+3*(1-y)
            self.assertEqual(program.replay(dict(x=x, y=y))[1], "1"*count+"0")
