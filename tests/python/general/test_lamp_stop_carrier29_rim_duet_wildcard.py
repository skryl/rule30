from itertools import product
from random import Random
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_wildcard as wire
from research.general.orbits.orbits import EXE


class DuetWildcard(TestCase):
    def test_encoding(self):
        self.assertEqual(len(wire.SCRUB), 102)
        for op, word in wire.WORDS.items():
            other = wire.WORDS[wire.relay.SWAP[op]]
            self.assertEqual(len(word), 3)
            self.assertEqual(word[1:], other[1:])
            self.assertEqual(int(word[0]) ^ int(other[0]), 1)
        with self.assertRaises(ValueError):
            wire.sequence("NIX")

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_contacts(self):
        rng = Random(30)
        for delay, program in ((0, ""), (1, "ININ"), (31, "NINI01N"), (456, "N")):
            stock = wire.patch(program, delay)
            for bit, right in product("01", ("0", "1", "1100100")):
                bits = bit+format(rng.getrandbits(2000), "02000b")
                with self.subTest(delay=delay, bit=bit, right=right):
                    row = wire.board(bits, program, delay=delay, right=right)
                    self.assertTrue(row.data.startswith(stock))
                    self.assertEqual(row[2*delay], int(bit))
                    report = wire.observe(bits, program, delay=delay, right=right)
                    wire.check(report, bits, program)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_operands(self):
        program = "N0I1"
        for bits, edit, force in product(("001111", "101111"), (None, *range(4)), (False, True)):
            with self.subTest(bits=bits, edit=edit, force=force):
                report = wire.observe(bits, program, delay=19, edit=edit, force=force)
                wire.check(report, bits, program, edit=edit, force=force)


if __name__ == "__main__":
    main()
