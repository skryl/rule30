from itertools import product
from os import getenv
from unittest import TestCase, skipUnless

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_release as release
from research.general.orbits.orbits import EXE


class PrimeRelease(TestCase):
    def test_pins(self):
        program = release.tally.compile_terms((("~y", 1),))
        values = {"x": 0, "y": 1}
        board = release.install(program, "~x", values, "00")
        self.assertEqual(board.base % 8, 0)
        self.assertEqual((board.row.left, board.row.right), ("0", "0"))
        self.assertEqual(board.target, board.row.start)
        for pins, pin in [("10", board.selector), ("01", board.target)]:
            other = release.install(program, "~x", values, pins)
            self.assertEqual(board.row.start, other.row.start)
            self.assertEqual(board.row[pin], 0)
            self.assertEqual(other.row[pin], 1)
            self.assertEqual(board.row.data[2:], other.row.data[2:])

    @skipUnless(EXE.is_file(), "compile orbit_fast for the weighted control")
    def test_single(self):
        program = release.tally.compile_terms(())
        for x in (0, 1):
            _, natural, edited = release.replay(program, "~x", {"x": x}, "10", intervention=True)
            self.assertEqual(natural[1:], (0, 1-x, 1-x, x))
            self.assertEqual(edited[1:], (0, 1-x, x, 1-x))

    @skipUnless(EXE.is_file() and getenv("RULE30_PRIME_RELEASE") == "1",
                "set RULE30_PRIME_RELEASE=1 for the complete truth table")
    def test_all(self):
        program = release.tally.compile_terms((("~y", 1),))
        for q, b, d, f in product((0, 1), repeat=4):
            values = {"x": 1-b, "y": 1-q}
            pins = f"{d}{f}"
            board, natural, edited = release.replay(program, "~x", values, pins, intervention=True)
            self.assertEqual(board.contact(q)[0], 250311+48*q)
            self.assertEqual(natural[1:3], (q, b))
            for result, bit in ((natural, b), (edited, 1-b)):
                self.assertEqual(result[3], f ^ (bit if d else q))
                self.assertEqual(result[4], 1 ^ f ^ (q & (1-d)) ^ bit)

    @skipUnless(EXE.is_file(), "compile orbit_fast for the periodic relay")
    def test_periodic(self):
        program = release.tally.compile_terms(())
        for x in (0, 1):
            board, natural, edited = release.replay(program, "~x", {"x": x}, "10",
                                                    intervention=True, relay=65)
            self.assertEqual(len(board.row.left), 656)
            self.assertEqual(natural[2:4], (1-x, 1-x))
            self.assertEqual(edited[2:4], (1-x, x))
            t, z = board.contact(0)
            self.assertEqual(board.visit(0, 65), (t+27*65, z-1-14*65))
        with self.assertRaises(ValueError):
            release.install(program, "~x", {"x": 1}, "11", periodic=True)

    def test_rejected(self):
        program = release.tally.compile_terms(())
        for pins in ("", "1", "0X", "001"):
            with self.assertRaises(ValueError):
                release.install(program, "~x", {"x": 1}, pins)
