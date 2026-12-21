from itertools import product
from os import getenv
from unittest import TestCase, skipUnless

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_flag as flag


class PrimeFlag(TestCase):
    def test_fields(self):
        self.assertEqual([len(p) for p in flag.ADD], [578, 578])
        self.assertEqual(len(flag.BALANCE), 994)
        self.assertEqual([(i, x, y) for i, (x, y) in enumerate(zip(*flag.ADD)) if x != y],
                         [(21, "0", "1")])
        self.assertEqual(flag.scaled(flag.tally.compile_terms((("~x", 8),))).capacity, 40)

    @skipUnless(flag.PRELOAD.is_file(), "build preload_fast to compare launch rows")
    def test_wiring(self):
        program = flag.tally.compile_terms(())
        low = flag.install(program, {}, "000", "00")
        self.assertEqual((low.wall, low.origin, low.contact(0)), (34126, 22078, (22078, -12048)))
        self.assertEqual(low.row.left, flag.nor.RECORDS[0])
        self.assertEqual(low.row.right, "0")
        self.assertEqual(len(low.row.data), low.wall+2184)
        self.assertEqual(low.row[low.pin(20)], 0)
        for j in range(5):
            data = "0"*j+"1"+"0"*(4-j)
            board = flag.install(program, {}, data[:3], data[3:])
            self.assertEqual(board.contact(0), low.contact(0))
            self.assertEqual(board.row.left, low.row.left)
            site = low.literal(j) if j < 3 else low.pin(j-3)
            self.assertEqual(int(board.row.data, 2)-int(low.row.data, 2), 1 << -site)
            self.assertEqual((board.row[site], low.row[site]), (1, 0))

    @skipUnless(flag.EXE.is_file() and flag.PRELOAD.is_file(),
                "build orbit_fast and preload_fast to replay the unmodified orbit")
    def test_zero(self):
        program = flag.tally.compile_terms(())
        for bits in product("01", repeat=3):
            natural, edited = flag.replay(program, {}, "".join(bits), "001", count=5, at=0)
            x = int("1" in bits)
            self.assertEqual(natural[1], 1-x)
            self.assertEqual(natural[2], [(1-x, 0, x), (x, 0, 1-x),
                                          (1-x, 1, 0), (0, 0, 1), (1, 0, 0)])
            self.assertEqual(edited[2][0], (x, 0, 1-x))
            self.assertEqual(edited[2][1], (1-x, 0, x))
            self.assertEqual(edited[2][3:], natural[2][3:])

    @skipUnless(flag.EXE.is_file() and flag.PRELOAD.is_file() and getenv("RULE30_PRIME_FLAG") == "1",
                "set RULE30_PRIME_FLAG=1 for the weighted replays")
    def test_formula(self):
        program = flag.tally.compile_terms((("~x", 1),))
        for x in (0, 1):
            natural, _ = flag.replay(program, {"x": x}, "", "001011", count=6)
            self.assertEqual(natural[1], x)
            self.assertEqual(natural[2][:3], [(x, 0, 1-x), (1-x, 0, x), (x, 1, 0)])

    def test_rejected(self):
        with self.assertRaises(ValueError):
            flag.plate(0)
        for bits, pins in (("x", "1"), ("1", "2")):
            with self.assertRaises(ValueError):
                flag.install(flag.tally.compile_terms(()), {}, bits, pins)
