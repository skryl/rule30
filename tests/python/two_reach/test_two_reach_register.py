from itertools import product
from pathlib import Path
import re
from unittest import TestCase

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.two.five_maps.two_five_maps import CODES, MAPS, codes, compile_map
from research.two_reach.race.two_reach_race import Job
from research.two_reach.register import two_reach_register as reg


def simple(kind):
    return Job((I(kind),), State(0, 0, 0), 1)


class RegisterTest(TestCase):
    def test_library(self):
        path = Path(__file__).resolve().parents[3]/"Rule30"/"TwoReachRegisterLibrary.lean"
        certificate = tuple(int(w, 16) for w in re.findall(r"0x[0-9a-f]+", path.read_text()))
        self.assertEqual(certificate, tuple(reg.certificate()))
        self.assertEqual(len(certificate), 256)
        for f in product(range(4), repeat=4):
            for positive, event in product((False, True), repeat=2):
                code = reg.condition(f, positive)
                expected = f if event == positive else tuple(range(4))
                self.assertEqual(tuple(reg.apply(code, event, i) for i in range(4)), expected)

    def test_all_branch_pairs(self):
        options = tuple(reg.library())
        first = [reg.condition(f, False) for f in options]
        second = [reg.condition(f, True) for f in options]
        for f, u in zip(options, first):
            for g, v in zip(options, second):
                code = reg.join(u, v)
                self.assertEqual(len(code), 7)
                for e, goal in enumerate((f, g)):
                    self.assertEqual(tuple(reg.apply(code, e, i) for i in range(4)), goal)

    def test_stream(self):
        halt, loop = simple("halt"), simple("incX")
        no, yes = (1, 2, 3, 0), (2, 1, 3, 1)
        miss = reg.decision(halt, loop, 0, no, yes)
        hit = reg.decision(halt, halt, 0, no, yes)
        self.assertEqual(len(miss), len(hit))
        words = (miss, hit, miss, hit)
        row = reg.patch(words, 1)
        self.assertEqual(row.start, -19*sum(map(len, words)))
        for n in range(1, len(words)+1):
            short = reg.patch(words[:n], 1)
            self.assertTrue(row.data.endswith(short.data))
        for s in range(4):
            self.assertEqual(row.data[:-8], reg.patch(words, s).data[:-8])
            expected = [s]
            for f in (no, yes, no, yes):
                expected.append(f[expected[-1]])
            self.assertEqual(reg.replay(words, s), tuple(expected))

    def test_controlled_edit(self):
        # An actual change to one raw cell is absorbed or retained
        # depending on the value of a different carried site.
        move = (1, 2, 3, 0)
        words = (reg.instruction((), move, (0, 0, 0, 0)),)*6
        self.assertEqual(len(words[0]), 82)
        for edit in range(5):
            expect = [0]
            for i in range(6):
                s = expect[-1]
                expect.append(move[s ^ int(i == edit and s >= 2)])
            self.assertEqual(reg.replay(words, 0, edit), tuple(expect))
        with self.assertRaises(ValueError):
            reg.replay(words, 0, 6)

    def test_four_independent_addresses(self):
        # Execute the physical map words through their two-turn transition table.
        # The all-tick replay test above covers the single-test circuit.
        operations = dict(zip(CODES, MAPS))
        questions = tuple(tuple(codes(compile_map(order)))
                          for order in (reg.ID, (1, 2, 3, 4, 0)))
        no, yes = (2, 2, 1, 0), (0, 3, 3, 1)
        for pattern in product((0, 1), repeat=4):
            states = reg.ENCODE
            for m, word in enumerate(reg.card((questions[i] for i in pattern), no, yes)):
                self.assertEqual(len(word), 82+6*(720+4*40))
                self.assertTrue(all(c == 140453 for c in word[1::2]))
                for code in word[::2]:
                    states = tuple(operations[code][s] for s in states)
                expected = tuple((yes if e else no)[q] for q, e in enumerate(pattern))
                key = sum(e << q for q, e in enumerate(pattern))
                self.assertEqual(tuple(reg.ENCODE.index(s) for s in states),
                                 expected if m >= key else tuple(range(4)))
