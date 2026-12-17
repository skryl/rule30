from collections import Counter
from itertools import product
import unittest

from research.bobbin.logic_gate.bobbin_logic_gate import (
    INPUTS, NAND, PAIRS, compact, install, outputs, program, replay,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class GateTests(unittest.TestCase):
    def test_basis(self):
        for goal in product(range(5), repeat=4):
            w = program(goal)
            self.assertLessEqual(len(w), 114)
            self.assertEqual(tuple(drive(s, w)[0] for s in INPUTS), outputs(goal))

    def test_all_tables_on_the_binary_source(self):
        counts = Counter()
        for goal in product(range(5), repeat=4):
            w = compact(goal)
            counts[len(w)] += 1
            for (a, b), expected in zip(PAIRS, goal):
                r = replay(w, a, b)
                self.assertEqual(r.output, expected)
                self.assertLessEqual(r.input_bits, 69)
                tape = install(w, a, b)
                # Independently tick the literal source up to the selected command.
                for active, data in SOURCE.states(tape, r.command_tick):
                    pass
                self.assertEqual(active, expected)
                self.assertTrue(data.startswith("1"))
                phase, updated = tuple(SOURCE.states(data, 1, active))[-1]
                self.assertEqual(phase, (r.command_tick+1) % 5)
                self.assertEqual(updated, data[1:]+r.appendant)
        self.assertEqual(counts, {7: 5, 8: 49, 9: 134, 10: 215, 11: 181, 12: 41})

    def test_independent_slots(self):
        w = compact(NAND)
        base = install(w, 0, 0)
        for a, b in PAIRS:
            differences = [i for i, (x, y) in enumerate(zip(base, install(w, a, b))) if x != y]
            self.assertEqual(differences, [61]*b+[63]*a)

    def test_fresh_high(self):
        for goal in product(range(2), repeat=4):
            w = compact(goal)
            for a in (0, 1):
                r = replay(w, a, 1, erase=True)
                ordinary = replay(w, a, 0)
                self.assertEqual(r.output, ordinary.output)
                self.assertEqual(r.appendant, ordinary.appendant)
                self.assertEqual(r.cursor, ordinary.cursor)
                self.assertEqual(r.command_tick, ordinary.command_tick+5)

    def test_nand_dates(self):
        w = compact(NAND)
        self.assertEqual(w, tuple(map(int, "00223311440")))
        self.assertEqual([replay(w, a, b).command_tick for a, b in PAIRS], [246, 266, 256, 260])
        self.assertEqual(replay(w, 1, 1, erase=True).output, 1)

    def test_invalid_requests(self):
        with self.assertRaises(ValueError):
            compact((0, 0, 0, 5))
        with self.assertRaises(ValueError):
            replay(compact(NAND), 0, 0, erase=True)
