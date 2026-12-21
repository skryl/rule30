from itertools import product
from os import getenv
from unittest import TestCase, skipUnless

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_command as command
from research.general.orbits.orbits import EXE


class PrimeCommand(TestCase):
    def test_one_physical_pin_per_record(self):
        program = command.tally.compile_terms(())
        low = command.install(program, {}, "000")
        self.assertEqual(len(low.row.left), 744)
        self.assertEqual(low.row.right, "0")
        self.assertEqual(low.base % 36, 0)
        for j in range(3):
            high = command.install(program, {}, "0"*j + "1" + "0"*(2-j))
            changed = [site for site in range(low.row.start, 1)
                       if low.row[site] != high.row[site]]
            self.assertEqual(changed, [low.pin(j)])
            self.assertEqual((low.row[low.pin(j)], high.row[high.pin(j)]), (0, 1))
            self.assertEqual(high.row.left, low.row.left)
        self.assertEqual(low.row[low.pin(50)], 0)

    def test_literal_formula(self):
        program = command.tally.compile_terms((("~x", 18), ("~y", 1)))
        low, high = [command.install(program, {"x": b, "y": 0}, "01") for b in (0, 1)]
        self.assertEqual(low.wall, high.wall)
        self.assertEqual(low.base, high.base)
        self.assertEqual(low.row.start, high.row.start)
        diff = [(a, b) for a, b in zip(low.row.data, high.row.data, strict=True) if a != b]
        self.assertTrue(diff)
        self.assertEqual(set(diff), {("0", "1")})
        self.assertEqual(low.contact(18)[1], low.contact(0)[1])
        self.assertEqual(low.contact(18)[0] - low.contact(0)[0], 744)
        self.assertEqual(high.row[high.pin(1)], 1)

    def test_local_branches(self):
        program = command.tally.compile_terms(())
        for d, e in product((0, 1), repeat=2):
            pin = str(d) + str(e)
            natural, edited = command.replay(program, {}, pin, count=4, intervention=True)
            self.assertEqual(natural[1], 0)
            self.assertEqual(natural[2], [(0, d, 0, 2), (1, e, 1-e, 3+e),
                                          (0, 0, 0, 2), (1, 0, 1, 3)])
            self.assertEqual(edited[2], [(1, d, 1-d, 3+d), (0, e, 0, 2),
                                         (1, 0, 1, 3), (0, 0, 0, 2)])

    @skipUnless(EXE.is_file(), "compile orbit_fast for backend comparison")
    def test_scalar(self):
        program = command.tally.compile_terms(())
        rows = [command.replay(program, {}, "101", intervention=True, backend=b)
                for b in ("scalar", "auto")]
        self.assertEqual([r[1:] for r in rows[0]], [r[1:] for r in rows[1]])

    @skipUnless(EXE.is_file() and getenv("RULE30_PRIME_COMMAND") == "1",
                "set RULE30_PRIME_COMMAND=1 for the million-tick replays")
    def test_weighted_command(self):
        program = command.tally.compile_terms((("~x", 18), ("~y", 1)))
        for x, y, inhibit in product((0, 1), repeat=3):
            pins = "0" + str(inhibit) + "1"
            natural, edited = command.replay(program, dict(x=x, y=y), pins,
                                             count=4, intervention=True)
            self.assertEqual(natural[1], 18*(1-x) + 1-y)
            self.assertEqual(natural[2][0][2], (1-x)*(1-inhibit))
            self.assertEqual(edited[2][0][2], x)

    def test_first_patch(self):
        board = command.install(command.tally.compile_terms(()), {}, "1")
        t = board.contact(0)[0]+287
        engine, report = command.first_response(board.row, board.receiver, t)
        self.assertEqual(report, (t, 0, 0, 2))
        self.assertEqual(command.first_response(board.row, board.receiver, t-1)[1], None)
        if EXE.is_file():
            scalar = command.first_response(board.row, board.receiver, t, "scalar")
            self.assertEqual(scalar[1], report)

    @skipUnless(EXE.is_file() and getenv("RULE30_PRIME_COMMAND") == "1",
                "set RULE30_PRIME_COMMAND=1 for the weighted patch replays")
    def test_weighted_patch(self):
        program = command.tally.compile_terms((("~x", 18),))
        for x, d in product((0, 1), repeat=2):
            board = command.install(program, {"x": x}, "1"+str(d))
            through = board.contact(program.capacity)[0]+287
            _, report = command.first_response(board.row, board.receiver, through)
            self.assertEqual(report, (through-744*x, 1-x, (1-x)*(1-d), 2+(1-x)*(1+d)))

    @skipUnless(EXE.is_file(), "compile orbit_fast for the 31-station replay")
    def test_station_array(self):
        board = command.install(command.tally.compile_terms(()), {}, "100111010001")
        sites = [board.station(j) for j in range(31)]
        _, packets = command.reports(board.row, sites, board.contact(0, 30)[0]+287)
        for j, packet in enumerate(packets):
            b, d = j % 2, board.row[board.pin(j)]
            self.assertEqual(packet, (board.contact(0, j)[0]+287, b, b*(1-d), 2+(1+d)*b))

    def test_rejected(self):
        program = command.tally.compile_terms(())
        with self.assertRaises(ValueError):
            command.install(program, {}, "02")
        with self.assertRaises(ValueError):
            command.install(program, {}, "").contact(1)
        with self.assertRaises(ValueError):
            command.replay(program, {}, "", count=0)
