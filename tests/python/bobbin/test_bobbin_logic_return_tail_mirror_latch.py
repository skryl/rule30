"""Source-level register reuse, coupling and branch tests."""
from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_latch import (
    CELL, DIRECT, INVERTED, GATE, Latch, STOP, replay,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, send


def local(word, path):
    phase = ''
    digits = tuple(map(int, word))
    for p in path:
        q, digits = send(int(p), digits)
        phase += str(q)
    return phase, ''.join(map(str, digits))


def answer(op, a, b):
    return bool({'and': a and b, 'nand': not (a and b), 'nor': not (a or b),
                 'xor': a ^ b}[op])


class LatchReplay(unittest.TestCase):
    def test_marker(self):
        for b in (0, 1):
            w = CELL[b]
            for i in range(100):
                phase, w = local(w, '103')
                self.assertEqual((phase, w), ('134', CELL[b ^ ((i+1) % 2)]))
                self.assertEqual(local(w, DIRECT[0]), (DIRECT[1], '3'*CELL.index(w)))
                self.assertEqual(local(w, INVERTED[0]), (INVERTED[1], '3'*(1-CELL.index(w))))

    def test_repeated_gate(self):
        for n, op, a, b in product((0, 1, 2), GATE, (0, 1), (0, 1)):
            report = replay(n, op, a, b)
            truth = answer(op, a ^ (n % 2), b ^ (n % 2))
            self.assertEqual((report.stored, report.destination), (truth, STOP[truth]))

    def test_independent_controls(self):
        m = Latch()
        for op in GATE:
            controls = m.parts(4, op, 0, 0, STOP)
            for a, b in product((0, 1), repeat=2):
                changes = m.parts(4, op, a, b, STOP)
                changed = [i for i, (x, y) in enumerate(zip(controls, changes)) if x != y]
                self.assertEqual(changed, [1]*a+[3, 5]*b+[7]*a)

    def test_destinations(self):
        branches = State(0, (4, 0, 4)), State(3, (1, 2, 3))
        for a, b in product((0, 1), repeat=2):
            result = replay(5, 'and', a, b, branches)
            self.assertEqual(result.destination, branches[not a and not b])

    def test_invalid(self):
        for args in [(-1, 'and', 0, 0), (3, 'bad', 0, 0), (1, 'xor', 2, 0)]:
            with self.assertRaises(ValueError):
                replay(*args)
