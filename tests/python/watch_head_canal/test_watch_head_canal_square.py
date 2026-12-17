import unittest
from itertools import product

from research.watch_head_canal.dual.watch_head_canal_dual import launch
from research.watch_head_canal.duplex.watch_head_canal_duplex import replay
from research.watch_head_canal.square.watch_head_canal_square import controls, entry, raw, verify


def transition(word, table, state):
    for b in word:
        state = table[2*state+b]
    return state


class SquareTest(unittest.TestCase):
    def test_source(self):
        for n, first in enumerate((479, 3559, 11399, 27905, 52559)):
            self.assertEqual(verify(n).mark, first)
        self.assertEqual(verify(3).halvings, 7)

    def test_rank(self):
        for i in (None, 0):
            for z in (0, 1):
                w = raw(1, i, z)
                self.assertEqual(entry(w), launch(0, w))

    def test_all_two_state_machines(self):
        n = 3
        normal = raw(n)
        faults = tuple(raw(n, i, z) for i, z in product(range(n), (0, 1)))
        for table in product(range(2), repeat=4):
            for state in range(2):
                target = transition(normal, table, state)
                for x in faults:
                    self.assertEqual(transition(x, table, state), target)

    def test_control_diagnostics(self):
        n = 3
        for p in range(n+1):
            passing = controls(n, raw(n, p if p < n else None, opened=True), p)
            self.assertIsNone(replay(1, 0x15, passing).first_loss)
            self.assertEqual(replay(1, 0x15, passing, head=True).first_loss, 9928)
            for i in range(n):
                pairs = controls(n, raw(n, i, 1), p)
                self.assertEqual(pairs, controls(n, raw(n, i, 0), p))
                v = replay(1, 0x14, pairs)
                self.assertEqual(v.registers, (1,)*(i+2)+(0,)*(n-i))
                self.assertIsNone(v.first_loss)
                self.assertEqual(replay(1, 0x14, pairs, change=(i+1, 1)).first_alarm, 9929)


if __name__ == "__main__":
    unittest.main()
