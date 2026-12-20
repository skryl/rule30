from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_ages import (
    A, DIGITS, LEFT, RIGHT, SUFFIX, UNIT, X, Ages, population, replay, value,
)
from research.bobbin.logic_return.bobbin_logic_return_calls import PULSES, execute
from research.bobbin.logic_return.bobbin_logic_return_race import read
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, send


def go(phases, w):
    out = []
    u = tuple(map(int, w))
    for q in phases:
        state = send(int(q), u)
        u = state.ones
        out.append(str(state.write))
    return ''.join(out), ''.join(map(str, u))


class TestAges(unittest.TestCase):
    def test_adapters(self):
        self.assertEqual(go(SUFFIX, '2'), (SUFFIX, UNIT))
        for b in (0, 1):
            self.assertEqual(len(A[b]), 81)
            self.assertEqual(len(X[b]), 81)
            self.assertEqual(go(X[b][:6], LEFT), (PULSES[b], ''))
            self.assertEqual(go(PULSES[b], RIGHT), (A[b][1:7], ''))

    def test_ages(self):
        for b in (0, 1):
            self.assertEqual(go(A[b], UNIT*DIGITS[b]), (X[b], ''))
            self.assertEqual(go(X[b], UNIT*5), (X[b], UNIT))
            for n in range(9):
                self.assertEqual(go(A[b], UNIT*(DIGITS[b]+5*n)), (X[b], UNIT*n))

    def test_values(self):
        seen = set()
        for k in range(8):
            for w in product('01', repeat=k):
                s = ''.join(w)
                self.assertNotIn(value(s), seen)
                seen.add(value(s))
                self.assertEqual(value(s+'10'), value(s)+5**k*value('10'))

    def test_common_program(self):
        machine = Ages()
        words = ('0213', '140')
        c = machine.controller(tuple(map(machine.text, words)))
        for xs in ('0', '11', '011', '1001'):
            raw, node = machine.queue(xs, c)
            _, t, _, raw, node = execute(raw, node, 81)
            target = tuple(map(int, UNIT*value(xs[1:])+words[int(xs[0])]))
            self.assertEqual(read(raw, node, t), State(3, target))

    def test_replay(self):
        for s, result in [('10110', '0110011'), ('00110', '0110'), ('0', '')]:
            report = replay(s, '011')
            self.assertEqual(report.remaining, result)
            self.assertEqual(report.copies, value(result))

    def test_compressed_check(self):
        m = Ages()
        v = value('10'*25)
        raw, node = m.install3(m.units(v))
        self.assertEqual(population(raw, node, 0), v)
        for w in ('0', '030404'):
            raw, node = m.install3(m.text(w))
            with self.assertRaises(ValueError):
                population(raw, node, 0)

    def test_bad_inputs(self):
        m = Ages()
        for bad in (lambda: m.controller((0,)), lambda: m.units(-1), lambda: value('012'),
                    lambda: m.program(0, '0')):
            with self.assertRaises(ValueError):
                bad()
