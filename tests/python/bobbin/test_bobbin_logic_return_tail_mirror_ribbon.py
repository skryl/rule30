"""Check the input, every low-bit choice and the exact five-rule source continuation."""
from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_ribbon import (
    Ribbon, code, digits, replay, run, tape,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan, send


class RibbonTests(unittest.TestCase):
    def test_gap_and_expansion(self):
        for b in range(2):
            for w in ('', '0', '1100101', '00101101'*61):
                body = [('literal', w), ('write', ('41032', '320')), ('expand', w)]
                e = ''.join('01' if d == '0' else '0' for d in w)
                v = '111'+tape(w)+body[1][1][b]+tape(e if b else w)
                res = run(*Ribbon().assemble(3, b, body, (1, 3)), 10)
                self.assertEqual(res.state, State((1, 3)[b], digits(v)))

    def test_cursors(self):
        for p, q, b in product(range(5), range(5), range(2)):
            out = run(*Ribbon().assemble(0, b, [('literal', '010')], (p, q)), 10)
            self.assertEqual(out.state, State((p, q)[b], (0, 2, 0)))

    def test_one_script(self):
        def raw(x, b):
            bits, root = Ribbon().boot(x, b)
            return bits.bits(root)
        states = [State(3, (0, 2, 3)), State(3, (4, 1, 1))]
        words = [raw(x, 0) for x in states]
        self.assertEqual(len(words[0]), len(words[1]))
        for state, word in zip(states, words):
            other = raw(state, 1)
            self.assertEqual([j for j, (a, b) in enumerate(zip(word, other)) if a != b], [0, 2])
        self.assertEqual(len(code(states[0])), 6*3+5+1)
        self.assertNotEqual(words[0], words[1])

    def test_binary_loader(self):
        for w in ('', '1', '0', '10101101', '111110111101110', '10001010011101'*7):
            s = scan(0, w)
            data = digits(tape(code(s)))
            self.assertEqual(replay(s, 1, 10).state, State(2, data))
            self.assertEqual(replay(s, 0, 10).state, State(0, data))
            self.assertEqual(replay(s, 0, 34).state, State(0, data))
            self.assertEqual(replay(s, 1).state, s)
            self.assertEqual(replay(s, 1, 15).state, send(*send(*send(*s))))

    def test_bad_inputs(self):
        for args in [(0, 1, [('literal', 'ab')], (0, 1)), (0, 1, [], (5, 1)),
                     (1, 3, [], (1, 1)), (0, 1, [('write', ('01',))], (1, 0))]:
            with self.assertRaises(ValueError):
                Ribbon().assemble(*args)
