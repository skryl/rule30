from itertools import product
from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_processor import (
    DONE, FIRE, LEFT, RESET, RIGHT, SELECTOR, STORE, TAIL, TOKEN, WAIT, Circuit, run,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


def emit(history, word):
    w = tuple(map(int, word))
    out = ''
    for q in history:
        p, w = send(int(q), w)
        out += str(p)
    return out, ''.join(map(str, w))


def digits(pool, root):
    value = pool.nodes[root]
    if isinstance(value, tuple):
        return digits(pool, value[0])+digits(pool, value[1])
    return value


class ProcessorTests(TestCase):
    def test_packet_library(self):
        for b in (0, 1):
            p, q = WAIT[b], FIRE[b]
            self.assertEqual(emit(p, LEFT), (q, ''))
            self.assertEqual(emit(q, RIGHT), (p, ''))
            self.assertEqual(emit(WAIT[0], STORE[b]), (p, ''))
            self.assertEqual(emit(p, RESET[b]), (DONE, ''))
            for i in range(5):
                self.assertEqual(emit(p, TOKEN[i]), (p, TOKEN[i]))
                self.assertEqual(emit(q, TOKEN[i]), (q, str(i)))
                for a in (0, 1):
                    w = ''.join(SELECTOR[a][int(d)] for d in TAIL[i])
                    self.assertEqual(emit(p, w), (p, str(i) if a == b else ''))
        self.assertEqual(emit(DONE, '1'), (DONE, '1'))

    def test_delay_through_unknown_bits(self):
        c = Circuit()
        for n in range(5):
            w = digits(c.pool, c.delay(n, c.text('4023')))
            for xs in product(WAIT, repeat=n):
                path = ''.join(xs)
                self.assertEqual(emit(path, w), (path, '4023'))

    def test_literal_nand(self):
        for x, y in product((False, True), repeat=2):
            gates = [x, y, (0, 1)]
            r = run(gates, literal=True)
            self.assertEqual(r, run(gates))
            self.assertEqual(r.sweeps, 21)
            self.assertEqual(r.queue, '01000' if x and y else '')
            self.assertEqual(r.commands % 5, 1)
            marker = run(gates, marker=True)
            self.assertEqual(marker.sweeps, 22)
            self.assertEqual(marker.queue, '10000' if x and y else '00100')

    def test_fanout_xor(self):
        for x, y in product((False, True), repeat=2):
            # Gate 2 feeds two independent later NAND instructions.
            r = run([x, y, (0, 1), (0, 2), (1, 2), (3, 4)])
            self.assertEqual(r.sweeps, 51)
            self.assertEqual(r.queue, '' if x != y else '01000')
            self.assertLessEqual(r.commands, 512*r.bits*r.sweeps)

    def test_gate_indices(self):
        for g in [False, True]:
            self.assertEqual(run([g]).queue, '' if g else '01000')
            self.assertEqual(run([g, (0, 0)]).queue, '01000' if g else '')
            self.assertEqual(run([g, (0, 10)]).queue, '')
            self.assertEqual(run([g, True, (1, 0)]).queue, '01000' if g else '')
        self.assertEqual(run([(0, 1)]).queue, '')
        self.assertRaises(ValueError, run, [])
        self.assertRaises(ValueError, run, [(1, -1)])
