from itertools import product
from unittest import TestCase

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.bobbin.logic_return.bobbin_logic_return import replay
from research.bobbin.logic_return.bobbin_logic_return_calls import PULSES
from research.bobbin.logic_return.bobbin_logic_return_complexity import (
    ENTER, LEVER, MIRROR, SWITCH, Instance, compile_qbf, height, run, stream,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


def emit(history, seq):
    w = tuple(map(int, seq))
    out = ''
    for q in history:
        p, w = send(int(q), w)
        out += str(p)
    return out, w


class ComplexityTests(TestCase):
    def test_routes(self):
        self.assertEqual(emit('000000', ENTER), (PULSES[0], ()))
        self.assertEqual(emit(PULSES[0], SWITCH), (PULSES[1], ()))
        for d in range(5):
            self.assertEqual(emit('0', LEVER[d]), ('0', (d,)))
            for history in PULSES:
                self.assertEqual(emit(history, MIRROR[d]), (history, (d,)))

    def test_stream_arbitrary_binary(self):
        # No input format promise. Includes empty and all-low queues.
        raw = Binary()
        for n in range(6):
            for xs in product('01', repeat=n):
                word = ''.join(xs)
                root = raw.literal(word)
                for h in range(7):
                    x = Instance(raw, root, h)
                    _, bits = replay(word, h)
                    expected = bits[-3] == '1' if len(bits) >= 3 else None
                    self.assertEqual(stream(x), expected)
                    self.assertEqual(run(x), expected)

    def test_quantifiers(self):
        cases = [
            ('A', 0, False), ('E', 0, True),
            ('A', (0, (0,)), False), ('E', (0, (0,)), False),
            ('A', ((0, (0,)),), True), ('E', (0,), True),
        ]
        for qs, e, expected in cases:
            w = compile_qbf(qs, e)
            self.assertEqual(w.sweeps, 7*len(qs)+height(e)+2)
            self.assertEqual(run(w), expected)
        w = compile_qbf('E', 0)
        self.assertEqual(w.raw.length[w.root], 3638714698969967040970705395)

    def test_small_literal_runs(self):
        for e, expected in [('T', True), (('T',), False), (('T', 'T'), True)]:
            w = compile_qbf('', e)
            text = w.raw.bits(w.root)
            self.assertEqual(replay(text, w.sweeps)[1][-3], str(int(expected)))
            self.assertEqual(stream(w), expected)
            self.assertEqual(run(w), expected)

    def test_shared_compilation(self):
        # The DAG grows polynomially while its represented queue has a far
        # larger number of bits. No attempt to unroll this run in the test.
        e = ((0, 1), ((1,), 2))
        for n in (4, 8, 16, 32):
            w = compile_qbf('AE'*(n//2), e)
            self.assertLess(len(w.raw.nodes), 1200*n*n)
            self.assertGreater(w.raw.length[w.root].bit_length(), n*n)
            self.assertEqual(w.sweeps, 7*n+4)
            for v in range(3, len(w.raw.nodes)):
                left, right = w.raw.nodes[v]
                self.assertLess(max(left, right), v)
                self.assertEqual(w.raw.length[v], w.raw.length[left]+w.raw.length[right])

    def test_errors_and_padding(self):
        self.assertRaises(ValueError, compile_qbf, 'N', 0)
        self.assertRaises(ValueError, compile_qbf, 'A', -1)
        self.assertRaises(ValueError, compile_qbf, 'AA', (0, 1), 0)
        self.assertTrue(run(compile_qbf('', 'T', 2)))
        self.assertFalse(run(compile_qbf('', 0)))
