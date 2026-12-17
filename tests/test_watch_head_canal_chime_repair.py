"""Independent full-cone checks for the damaged and repaired 0110 write."""
import unittest

from research.general.orbits.orbits import first, sample
from research.watch_head_canal.overview.watch_head_canal import SAFE, lay, verify_safe
from research.watch_head_canal.chime.watch_head_canal_chime import DATE, FLAG, POSITIVE, SITES, WORDS

ROW = lay(0, POSITIVE)
LOSS = (138, 171)
REPAIR = (170, 198)
CHANGED = (167, 169, 171, 175, 179, 180, 182, 184, 186, 188, 189, 193, 194, 198, 203)


class RepairTests(unittest.TestCase):
    def test_damage(self):
        # The light cone of the first edit ends at 203 on tick 170.
        win = [(DATE, 1, 211)]
        a = sample(ROW, win)[1][0]
        b = sample(ROW, win, flip=LOSS)[1][0]
        self.assertEqual(tuple(i+1 for i in range(len(a)) if a[i] != b[i]), CHANGED)
        self.assertEqual("".join(a[i-1] for i in SITES), FLAG)
        self.assertEqual("".join(b[i-1] for i in SITES), "0100")
        self.assertEqual(set(CHANGED).intersection(SITES), {198})

    def test_all_assignments(self):
        verify_safe()
        for w in WORDS:
            with self.subTest(word=w):
                edits = [LOSS] + [(DATE, j) for j, u, v in zip(SITES, "0100", w) if u != v]
                if w == FLAG:
                    self.assertEqual(edits, [LOSS, REPAIR])
                    self.assertEqual(first(ROW, "0010", 1195, site=-3, flips=edits)[1], 1195)
                    _, cells = sample(ROW, [(1182, -3, 4), (1194, 1, 16), (1195, -3, 4)],
                                      flips=edits)
                    self.assertEqual(cells, ["0011", "1101101101011000", "0010"])
                else:
                    self.assertIsNone(first(ROW, "0010", 806, site=-3, flips=edits)[1])
                    last = sample(ROW, [(806, 1, 11)], flips=edits)[1][0]
                    self.assertIn(int(last[::-1], 2), SAFE)
