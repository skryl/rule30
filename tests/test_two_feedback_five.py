from itertools import product
from pathlib import Path
import re
import unittest

from research.general.recurrent.recurrent import _evolve
from research.general.recurrent_program.recurrent_program import _ground
from research.two_feedback.five.two_feedback_five import MAPS, PACKETS, SEAL, SLOTS, board, evaluate, execute, replay
from research.two_feedback.full.two_feedback_search import path


class FiveTest(unittest.TestCase):
    def test_all_permutations(self):
        programs = {tuple(range(5)): ()}
        for _ in range(30):
            old = len(programs)
            for state, word in tuple(programs.items()):
                for i, action in enumerate(MAPS):
                    programs.setdefault(tuple(action[s] for s in state), word+(i,))
            if len(programs) == old:
                break
        self.assertEqual(len(programs), 120)
        for expected, word in programs.items():
            self.assertEqual(tuple(execute(word, j) for j in range(5)), expected)
            self.assertEqual(tuple(evaluate(word, j) for j in range(5)), expected)

    def test_every_right_tail(self):
        for bit, j in product(range(2), range(5)):
            width, z = 8, PACKETS[j]
            for q in SLOTS[bit]:
                rows, sizes, _ = path((z << 19) | q, width+19, 13)
                z, width = rows[-1], sizes[-1]
            self.assertGreaterEqual(width, 8)
            self.assertEqual(z & 255, PACKETS[MAPS[bit][j]])
        for u in range(4):
            z = (140453 << 2) | u
            expect = _evolve(z, 10) & 255
            for tail in range(256):
                self.assertEqual(_evolve(z | (tail << 20), 10) & 255, expect)

    def test_terminal(self):
        lean = Path(__file__).resolve().parents[1] / "Rule30"
        codes = (lean / "TwoFeedbackFiveSeal.lean").read_text()
        chunks = re.findall(r"block\d+ : List Nat := \[([^\]]+)\]", codes)
        self.assertEqual(tuple(int(z) for w in chunks for z in w.split(",")), SEAL)
        levels = [int(z, 16) for z in re.findall(
            "0x[0-9a-f]+", (lean / "RecurrentGate.lean").read_text().split("def plan")[0])]
        for j, z in enumerate(PACKETS):
            width = 8
            for q in SEAL:
                rows, sizes, _ = path((z << 19) | q, width+19, 13)
                z, width = rows[-1], sizes[-1]
            rows, sizes, _ = path((z << 779) | int(_ground(779), 2), width+779, 533)
            self.assertGreaterEqual(sizes[-1], 102)
            self.assertEqual(rows[-1] % (1 << 102), levels[6 if j == 0 else 2])

    def test_single_cell(self):
        for suffix in ((), (1,), (1, 0, 0, 1, 0)):
            a, b = (board((bit,)+suffix) for bit in range(2))
            self.assertEqual(a.start, b.start)
            changes = [i for i, (x, y) in enumerate(zip(a.data, b.data)) if x != y]
            self.assertEqual(changes, [len(a.data)-9])

    def test_cone(self):
        for word in ((), (0,), (1, 0, 0, 0, 1, 1, 0)):
            for edit in (None, *range(len(word))):
                out = replay(word, edit=edit)
                self.assertEqual(out.commands, word)
                changed = tuple(b ^ (edit == i) for i, b in enumerate(word))
                states = tuple(evaluate(changed[:i]) for i in range(len(word)+1))
                self.assertEqual(out.states, states)
                self.assertEqual(out.hits, (out.date,) if states[-1] == 0 else ())
