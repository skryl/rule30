"""All 52,488 live cases, delimiter positions and raw stationary traces."""

from itertools import product
from pathlib import Path
import unittest

from research.double_tape.three.double_tape_three import NEXT
from research.double_tape.three_short import double_tape_three_short as m
from research.double_tape.three_pair.double_tape_three_pair import clear, scan
from research.two.affine.two_affine import CHOICE, SHAPES, synthesize
from research.watch_head.fork.watch_head_fork import PRELOAD


class ShortTest(unittest.TestCase):
    def test_generated(self):
        self.assertEqual(m.search()[1], (6, 23, 212, 1061, 2705, 4975, 6265, 6537, 6561))
        file = Path(__file__).resolve().parents[3] / "Rule30/DoubleTapeThreeShortBook.lean"
        self.assertEqual(m.book(), file.read_text())

    def test_dispatches(self):
        for exits in product(range(3), repeat=8):
            words = tuple(m.command(exits, x, y) for x, y in product(range(2), repeat=2))
            for w, word in enumerate(words):
                self.assertEqual(len(word), 11)
                self.assertNotEqual(word[-1], 1)
                self.assertEqual([i for i in range(10) if word[i:i+2] == (1, 1)], [0])
                a, b = 0, 1
                for k in word:
                    a, b = NEXT[k][a], NEXT[k][b]
                self.assertEqual((a, b), exits[2*w:2*w+2])
            for a, b, c, d in zip(*words):
                self.assertTrue((a == b and c == d) or (a == c and b == d))

    def test_arguments(self):
        for bad in ((), (1,)*7, (0, 1, 2, 3)*2, (False,)*8):
            with self.assertRaises(ValueError):
                m.pack(bad)
        with self.assertRaises(ValueError):
            tuple(m.keys((), 0, 1))
        plan = synthesize(CHOICE, SHAPES)
        with self.assertRaises(ValueError):
            m.install(CHOICE, plan, 0, 1, 2)
        with self.assertRaises(ValueError):
            m.install(CHOICE, plan, -1, 1, 0)

    @unittest.skipUnless(PRELOAD.is_file(), "physical installation uses preload_fast")
    def test_orbit(self):
        plan = synthesize(CHOICE, SHAPES)
        n = 24
        row = m.install(CHOICE, plan, 0, 1, 1)
        self.assertEqual(len(row.data), 16662+45551*n)
        script = tuple(m.keys(plan, 0, 1))
        for q, r in ((1, row), (0, clear(row))):
            states, hits = scan(r, n, turn=m.TURN)
            self.assertEqual(len(states), n+1)
            self.assertEqual(hits[0] if hits else None, 13332 if q else None)
            self.assertEqual([i*m.TURN for i, label in enumerate(states) if label == 2], hits)
            trit = q
            for i in range(n+1):
                self.assertEqual(states[i], trit)
                for k in script[11*i:11*(i+1)]:
                    trit = NEXT[k][trit]


if __name__ == "__main__":
    unittest.main()
