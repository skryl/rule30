"""Certificate, truth-table and continuous-cone checks for the nine packets."""
from itertools import product
from pathlib import Path
import random
import re
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.two.nine.two_nine import (ACTIONS, KEYS, LOOKUP, PACKETS, SWITCH, WIDTH, codes, compile_map,
                      evaluate, execute, prefix, read, replay, switch)


class Keys(unittest.TestCase):
    def test_packet_keys(self):
        self.assertEqual(len(LOOKUP), 9)
        for s, k in product(range(9), range(4)):
            self.assertEqual(read(PACKETS[s]), s)
            self.assertLess(PACKETS[s], 1 << WIDTH[s])
            for upper in range(128):
                self.assertEqual(execute((k,), s, upper=upper), ACTIONS[k][s])
        self.assertEqual(tuple(map(len, KEYS)), (1, 3, 4, 4))

    def test_lean_certificate(self):
        src = Path(__file__).resolve().parents[1]/"Rule30"/"TwoNineSwitch.lean"
        values = [int(s, 16) for s in re.findall("0x[0-9a-f]+", src.read_text())]
        self.assertEqual(values, [int("1"+w[::-1], 4) for row in SWITCH for w in row])

    def test_all_switches(self):
        for merge, a, b in product((False, True), range(9), range(9)):
            w = switch(a, b, merge)
            self.assertEqual(len(codes(w)), 43)
            for i in range(9):
                desired = b if i == a else a if i == b and not merge else i
                self.assertEqual(evaluate(w, i), desired)
                self.assertEqual(execute(w, i, upper=0xabcd), desired)

    def test_all_ranks(self):
        randomizer = random.Random(9)
        for rank in range(1, 10):
            indices = randomizer.sample(range(9), rank)
            table = indices+randomizer.choices(indices, k=9-rank)
            randomizer.shuffle(table)
            w = compile_map(table)
            self.assertEqual(len(codes(w)), 387)
            self.assertEqual([execute(w, i) for i in range(9)], table)
            self.assertEqual([evaluate(w, i) for i in range(9)], table)

    def test_errors(self):
        for table in ((0,)*8, (0,)*10, (9,)*9, (-1,)*9):
            with self.assertRaises(ValueError):
                compile_map(table)
        for key in (-1, 4):
            with self.assertRaises(ValueError):
                execute([key], 0)
        for x in (-1, 9):
            with self.assertRaises(ValueError):
                prefix([], x)
        with self.assertRaises(ValueError):
            execute([], 0, upper=-1)
        with self.assertRaises(ValueError):
            read(0)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_empty(self):
        self.assertEqual(replay([], 6), [6])

    def test_common_tape(self):
        program = [(1,), (2,), (3,), (0,), (0, 1, 2, 3)]
        flat = sum(program, ())
        boards = [prefix(flat, i) for i in range(9)]
        m = 19*len(codes(flat))
        for i, board in enumerate(boards):
            self.assertEqual(board.start, -m)
            self.assertEqual(board.data[:m], boards[0].data[:m])
            out = [i]
            for w in program:
                out.append(evaluate(w, out[-1]))
            self.assertEqual(replay(program, i, left="011", right="11001"), out)

    def test_composition(self):
        table = (1, 2, 8, 4, 5, 7, 8, 1, 0)
        self.assertEqual(replay([compile_map(table)]*4, 0), [0, 1, 2, 8, 0])


if __name__ == "__main__":
    unittest.main()
