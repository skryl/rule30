from itertools import product
from pathlib import Path
import re
import unittest

from research.general.recurrent.recurrent import _evolve
from research.two_feedback.overview.two_feedback import MASK
from research.two_feedback.cross.two_feedback_cross import (
    ACTIONS, DENSE, LEVELS, TURNS, Rule, certificates, compile_board,
    cost, packed, replay, synthesize,
)


def transfer(word):
    f = tuple(range(4))
    for j in word:
        f = tuple(ACTIONS[j][i] for i in f)
    return f


class CrossTest(unittest.TestCase):
    def test_shields(self):
        for q in DENSE:
            self.assertLess(q, 1 << 19)
            for a in range(2):
                z = (q << 1) | a
                expect = _evolve(z, 10) & 127
                for b in range(128):
                    self.assertEqual(_evolve(z | (b << 20), 10) & 127, expect)

    def test_certificates(self):
        plans = list(certificates())
        self.assertEqual(len(plans), 4)
        for _, steps, lock in plans:
            self.assertEqual(len(steps), 42)
            self.assertEqual(sum(map(int, lock)), 13*42)
            for _, step in steps:
                self.assertEqual(sum(map(int, step)), 13)

    def test_packets(self):
        for j, level in product(range(4), repeat=2):
            for suffix in (0, (1 << 700)-1, int("0011101"*100, 2)):
                z = LEVELS[level] | (suffix << 102)
                for q in TURNS[j]:
                    z = _evolve((z << 19) | q, 13)
                self.assertEqual(z & MASK, LEVELS[ACTIONS[j][level]])

    def test_all_transfers(self):
        for f in product(range(4), repeat=4):
            word = synthesize(f)
            self.assertEqual(transfer(word), f)
            self.assertEqual(cost(word), 12)
        lean = Path(__file__).resolve().parents[3] / "Rule30"
        library = (lean / "TwoFeedbackCrossLibrary.lean").read_text()
        self.assertEqual([int(q, 16) for q in re.findall("0x[0-9a-f]+", library)], list(packed()))
        code = (lean / "TwoFeedbackCross.lean").read_text().split("def codes : List Nat := [")[1].split("]")[0]
        self.assertEqual(tuple(map(int, code.split(","))), DENSE)
        with self.assertRaises(ValueError):
            synthesize((0, 1, 2, 4))

    def test_permutations(self):
        swap, cycle = (3, 0, 0, 0, 3), (3, 0)
        self.assertEqual(transfer(swap), (1, 0, 2, 3))
        self.assertEqual(transfer(cycle), (2, 0, 1, 3))
        self.assertEqual(transfer(swap+cycle)[0], 0)
        self.assertEqual(transfer(cycle+swap)[0], 2)
        self.assertEqual(transfer((0, 3, 3)), (2, 1, 0, 3))

    def test_live_branch(self):
        rules = (Rule(0, ACTIONS[3], 8),)
        row, times = compile_board(rules, 1, 1, 0)
        self.assertEqual(times, (0, 16))
        tick = 13*((len(row.data)-102)//72)+4
        a, b = replay(row, times), replay(row, times, {0: 1})
        self.assertEqual(a.samples[0], b.samples[0])
        self.assertEqual((a.samples[1].pc, a.samples[1].first_zero), (1, 0))
        self.assertEqual((b.samples[1].pc, b.samples[1].first_zero), (1, 1))
        self.assertEqual((a.hits, b.hits), ((tick,), ()))
        for y, pc in product(range(2), repeat=2):
            alt, _ = compile_board(rules, 1, y, pc)
            self.assertEqual(alt.data[:-102], row.data[:-102])

    def test_bottom_entry(self):
        rules = (Rule(0, ACTIONS[3], 4),)
        row, times = compile_board(rules, 2, 2, 1)
        self.assertEqual(times, (0, 3, 19))
        trace = replay(row, times)
        self.assertEqual([s.y_small for s in trace.samples], [0, 1, 1])
        self.assertEqual([s.x_zero for s in trace.samples], [0, 0, 1])
        self.assertEqual([s.pc for s in trace.samples], [1, 1, 1])
        self.assertEqual(trace.hits, (13*((len(row.data)-102)//72)+4,))
