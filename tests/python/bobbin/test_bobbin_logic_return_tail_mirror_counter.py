"""A live command stream and the counter's terminal reader."""
from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_counter import (
    CELL, Counter, EAST, PATH, POLICIES, WAIT, WEST, replay,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


def check(word, path):
    trail = ''
    digits = tuple(map(int, word))
    for p in path:
        q, digits = send(int(p), digits)
        trail += str(q)
    return trail, ''.join(map(str, digits))


class Commands(unittest.TestCase):
    def test_local(self):
        for b in (0, 1):
            self.assertEqual(check(CELL[b], WAIT[0]), (WAIT[1], CELL[b]))
            self.assertEqual(check('3'*(1-b)+WEST, '30044112'), (PATH[b], ''))
            self.assertEqual(check(EAST+'3'*b, PATH[b]), ('32412044', ''))
            for n in (0, 1, 2, 14, 811):
                self.assertEqual(check('1'*n+'0', PATH[b]), (PATH[b], '1'*(n+2*b)+'0'))

    def test_only_marker_slots_change(self):
        c = Counter()
        words = '000', '001', '010', '100', '111'
        base = c.pieces(4, words[0])
        for w in words:
            current = c.pieces(4, w)
            changes = {i for i, pair in enumerate(zip(base, current)) if pair[0] != pair[1]}
            self.assertEqual(changes, {9+s*(3*i+2) for i, b in enumerate(w)
                                       if b == '1' for s in (-1, 1)})

    def test_shared(self):
        for word in ('', '0', '1', '01', '11', '101', '000', '0101'):
            report = replay(3, word)
            self.assertEqual(report.register, 3+2*word.count('1'))
            self.assertEqual((report.sweeps, report.outcome), (20*len(word), 'stored'))

    def test_all_terminal_masks(self):
        self.assertEqual(len(POLICIES), 32)
        for m, n in product(range(32), range(5)):
            self.assertEqual(replay(n, '', m).outcome,
                             'exhausted' if m >> n & 1 else 'live', (m, n))
        for t in ('00', '01', '10', '11'):
            self.assertEqual(replay(0, t, 16).outcome, 'exhausted' if t == '11' else 'live')

    def test_invalid(self):
        for args in [(-1, '', None), (3, '2', None), (1, '0', 39)]:
            with self.assertRaises(ValueError):
                replay(*args)
