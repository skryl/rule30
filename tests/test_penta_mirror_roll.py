import unittest
from itertools import product

from research.penta.mirror.penta_mirror import P, replay as reference
from research.penta.mirror_roll.penta_mirror_roll import (
    MASK, PHASES, TAGS, base, place, raw_words, replay, seed, sensor,
)


class RollTests(unittest.TestCase):
    def test_table(self):
        for a, b, t, r in product(range(2), range(2), range(17), range(26)):
            z = PHASES[a][t] | (PHASES[b][t] << 26)
            self.assertEqual(((z >> r) & MASK) in TAGS, (a, b, r) == (0, 1, 25))

    def test_mark(self):
        on, off = seed(), seed(False)
        self.assertEqual([i for i in range(-70, 100) if on[i] != off[i]], [25, 26])
        for y in range(-35, 100):
            for e, s in [(False, off), (True, on)]:
                for t, w in enumerate(raw_words(s, y, 88)):
                    self.assertEqual(sensor(y, t, e), w)
                    self.assertEqual(w in TAGS, e and y == t)

    def test_light_cone(self):
        y = base(2, 1, place(2, 1, 0))
        self.assertEqual(y, 69541)
        hits = []
        for t, w in enumerate(raw_words(seed(), y, y+20)):
            self.assertEqual(sensor(y, t), w)
            if w in TAGS:
                hits.append(t)
        self.assertEqual(hits, [y])

    def test_grouping(self):
        self.assertEqual(place(9922320, 496116, 0), 171152172893538716)
        for D, N in [(2, 1), (4, 3), (9922320, 496116)]:
            self.assertEqual(base(D, N, 1), 9)
            jump = P*(D-1)
            for k in range(10):
                i = place(D, N, k)
                self.assertEqual(base(D, N, i+1)-base(D, N, i), 27)
                self.assertEqual(base(D, N, i)+i, P*D*(N+k))
                for j in [i, i+1, i+32000, place(D, N, k+1)-1]:
                    self.assertEqual(base(D, N, j+jump), base(D, N, j)+P*(D+1))
                    self.assertEqual(base(D, N, j+2*jump) % 26, base(D, N, j) % 26)
        panels = {place(2, 1, k) for k in range(6)}
        for i in range(1, place(2, 1, 5)+1):
            self.assertIn(base(2, 1, i+1)-base(2, 1, i),
                          [27] if i in panels else [1, 2, 3])

    def test_feedback(self):
        self.assertEqual(replay(2, 1, "10011"), reference(2, 1, "10011"))
        self.assertEqual(replay(2, 1, "111", False), [])
