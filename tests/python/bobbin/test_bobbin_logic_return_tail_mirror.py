"""Independent checks of both literal inputs and all three command regimes."""
from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_mirror import (
    EAST, WEST, encode, frame, install, replay,
)
from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE


def literal(bits, west):
    code = WEST if west else EAST
    data = '2'
    for b in reversed(frame(bits)):
        data = ''.join(code[i] for i in data)
        if b == '1':
            data = data+'22' if west else '222'+data
    return ''.join('0'*int(d)+'1'+'0'*(4-int(d)) for d in data)+('' if west else '00')


def sweep(state):
    t, tape = state
    return t+len(tape), ''.join(TABLE[(t+i) % 5] for i, b in enumerate(tape) if b == '1')


def at(a, b):
    raw, node = install(a, b)
    state = (0, raw.bits(node))
    for _ in range(replay(a, b).decision_sweeps):
        state = sweep(state)
    return state


class Mirror(unittest.TestCase):
    def test_encoders(self):
        for bits in ('', '0', '1', '01', '10'):
            for west in [False, True]:
                raw = Binary()
                self.assertEqual(raw.bits(encode(raw, bits, west)), literal(bits, west))

    def test_independent_words(self):
        words = [''.join(w) for n in range(4) for w in product('01', repeat=n)]
        for a, b in product(words, repeat=2):
            expected = 'equal' if a == b else 'smaller' if a < b else 'greater'
            self.assertEqual(replay(a, b).order, expected)

    def test_terminal_binary(self):
        for a in ('', '0', '1', '01'):
            t, tape = sweep(at(a, a))
            self.assertEqual(tape, '')
            self.assertEqual(replay(a, a).commands, t)
        for a, b in [('', '0'), ('0', '1'), ('1', '11')]:
            state = sweep(at(a, b))
            later = sweep(sweep(state))
            self.assertEqual((state[0] % 5, state[1]), (later[0] % 5, later[1]))
            self.assertIn('1', state[1])
        for a, b in [('0', ''), ('1', '0'), ('11', '1')]:
            state = at(a, b)
            before = scan(*state)
            after = scan(*sweep(sweep(sweep(state))))
            self.assertEqual((before.write, after.write), (4, 4))
            self.assertGreater(len(after.ones), len(before.ones))
            self.assertEqual(tuple(d for d in after.ones if d != 1), before.ones)

    def test_large(self):
        report = replay('01'*10, '01'*10)
        self.assertEqual((report.order, report.decision_sweeps), ('equal', 84))
        self.assertGreater(report.commands, 10**32)
        self.assertLess(report.peak_nodes, 2000)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay('101', '21')
