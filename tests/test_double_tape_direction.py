import unittest
from itertools import product

from research.double_tape.direction import double_tape_direction as direction
from research.general.orbits.orbits import sample


class Direction(unittest.TestCase):
    def test_all_inputs(self):
        for p, q, r, t, s in product(range(2), repeat=5):
            first, = direction.replay(p, q, r, t, s, 1)
            self.assertEqual(first.gate, r ^ (p & q))
            self.assertEqual(first.after, (q+2*r+(1 if p else -1)) % 4)
            fire = q and (r == t) if p else (q and not r if t else not (q and r))
            self.assertEqual(first.result, s ^ fire)

    def test_up_and_down(self):
        up = direction.replay(1, 1, 0, 1, 0, 9)
        self.assertEqual([e.before+4*e.saved for e in up], [1, 2, 3, 4, 5, 6, 7, 0, 1])
        down = direction.replay(0, 1, 0, 1, 0, 9)
        self.assertEqual([e.before for e in down], [1, 0, 3, 2, 1, 0, 3, 2, 1])
        self.assertEqual([e.zero_after for e in down], [1, 0, 0, 0, 1, 0, 0, 0, 1])
        self.assertEqual([e.saved for e in down], [0, 1, 1, 1, 1, 0, 0, 0, 0])

    def test_reversal(self):
        rows = direction.replay(0, 1, 0, 1, 0, 6, switches=(1, 4))
        self.assertEqual([e.after for e in rows], [0, 1, 2, 3, 2, 1])
        self.assertEqual([e.direction for e in rows], [0, 1, 1, 1, 0, 0])

    def test_independent_cone(self):
        row = direction.extended(0, 1, 0, 1, 0)
        windows = [(1, 188, 1), (3, 190, 1), (4040, 4228, 1), (16160, 16346, 15)]
        down = sample(row, windows, "python")[1]
        self.assertEqual(down, ["0", "1", "0", f"{direction.word(0, 0, 0, 1, 1):015b}"[::-1]])
        up = sample(row, windows, "python", flip=(0, 196))[1]
        self.assertEqual(up[2:], ["1", f"{direction.word(1, 0, 1, 0, 0):015b}"[::-1]])

    def test_spill(self):
        positions, triples = direction.spill()
        self.assertEqual(positions, (189, 188, 186, 183))
        self.assertEqual([e[0] for e in triples], [1, 0, 1, 0])
        self.assertEqual(len({a ^ b ^ c for a, b, c in triples}), 1)


if __name__ == "__main__":
    unittest.main()
