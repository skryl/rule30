from itertools import product
from os import getenv
from unittest import TestCase, skipUnless

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_nor as nor
from research.general.orbits.orbits import EXE


class PrimeNor(TestCase):
    def test_data(self):
        program = nor.tally.compile_terms(())
        low = nor.install(program, {}, "000")
        self.assertEqual(low.base % 54, 0)
        self.assertEqual(len(low.row.left), 1092)
        self.assertEqual(low.row.right, "0")
        for j in range(3):
            high = nor.install(program, {}, "0"*j + "1" + "0"*(2-j))
            changed = [i for i in range(low.row.start, 1) if low.row[i] != high.row[i]]
            self.assertEqual(changed, [low.pin(j)])
            self.assertEqual((low.row[low.pin(j)], high.row[low.pin(j)]), (0, 1))
            self.assertEqual(high.row.left, low.row.left)
            self.assertEqual(low.row[low.pin(j+100)], 0)

    def test_handoff(self):
        program = nor.tally.compile_terms(())
        natural, edited = nor.replay(program, {}, "00101", count=6, at=1)
        self.assertEqual(natural[2], [(0, 0, 1, 3), (1, 0, 0, 2),
                                      (0, 1, 0, 4), (0, 0, 1, 3),
                                      (1, 1, 0, 2), (0, 0, 1, 3)])
        self.assertEqual(edited[2][1:3], [(0, 0, 1, 3), (1, 1, 0, 2)])
        self.assertEqual(natural[2][3:], edited[2][3:])

    @skipUnless(EXE.is_file(), "compile orbit_fast for all four-bit programs")
    def test_all(self):
        program = nor.tally.compile_terms(())
        for pins in product("01", repeat=4):
            recorded, _ = nor.replay(program, {}, "".join(pins), count=6)
            for at in range(4):
                natural, edited = nor.replay(program, {}, "".join(pins), count=6, at=at)
                self.assertEqual(recorded, natural)
                for j, (old, new) in enumerate(zip(natural[2], edited[2], strict=True)):
                    self.assertEqual(old[2] != new[2], j >= at and "1" not in pins[at:j+1])

    @skipUnless(EXE.is_file() and getenv("RULE30_PRIME_NOR") == "1",
                "set RULE30_PRIME_NOR=1 for the weighted replays")
    def test_weighted(self):
        program = nor.tally.compile_terms((("~x", 27),))
        for x, y in product((0, 1), repeat=2):
            natural, edited = nor.replay(program, {"x": x}, "00"+str(y), count=5, at=1)
            self.assertEqual(natural[1], 27*(1-x))
            self.assertEqual(natural[2][0][2], x)
            self.assertEqual(natural[2][1][0], x)
            self.assertEqual(natural[2][1][2], (1-x)*(1-y))
            self.assertEqual(edited[2][1][2], x)

    @skipUnless(EXE.is_file(), "compile orbit_fast for the all-tick scans")
    def test_listen(self):
        program = nor.tally.compile_terms(())
        pins = "101100010101"
        board = nor.install(program, {}, pins)
        _, results = nor.reports(board, 15)
        b = 0
        for j, (tick, incoming, output, label) in enumerate(results):
            self.assertEqual(tick, board.contact(0, j)[0]+455)
            d = int(pins[j]) if j < len(pins) else 0
            self.assertEqual(incoming, b)
            self.assertEqual(label, 2+(1-b)*(1+d))
            b = 1-int(b or d)
            self.assertEqual(output, b)

    def test_rejected(self):
        program = nor.tally.compile_terms(())
        with self.assertRaises(ValueError):
            nor.install(program, {}, "X")
        with self.assertRaises(ValueError):
            nor.install(program, {}, "01").contact(1)
        with self.assertRaises(ValueError):
            nor.replay(program, {}, "01", count=2, at=2)
