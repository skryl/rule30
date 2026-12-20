import re
import unittest
from itertools import product

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_visit_duet as d
from research.general.orbits.orbits import EXE


class Duet(unittest.TestCase):
    def check(self, i, a, first, second, backend="auto"):
        _, tick, x, y = d.execute(i, a, first, second, backend=backend)
        self.assertEqual(tick, 12*i+458)
        z = d.side(0, 1, a+i) % 64
        for mask, word in ((first, x), (second, y)):
            z ^= ((mask >> ((i+a) % 4)) & 1) << 5
            self.assertEqual(int(word, 2), z, (i, a, first, second))
        _, t, u, v = d.execute(i, a, first, second, trial=True, backend=backend)
        self.assertEqual((t, u), (tick, x))
        self.assertEqual(int(v, 2) ^ int(y, 2), 32)

    def test_encodings(self):
        s = REPO_ROOT.joinpath("Rule30/GridRevisitVisitDuetData.lean").read_text()
        self.assertEqual(re.findall('parse "([01]+)"', s), list(d.WORDS.values()))
        self.assertEqual(list(d.WORDS), list(product(d.FIRST, d.SECOND)))
        self.assertEqual(len(set(d.WORDS.values())), 20)
        rows = [d.install(3, 2, *key) for key in d.WORDS]
        for row in rows:
            self.assertEqual(row.start, rows[0].start)
            self.assertEqual(row.data[:-row.start], rows[0].data[:-row.start])
            self.assertEqual(row.data[696-row.start:], rows[0].data[696-row.start:])
        for w in d.WORDS.values():
            self.assertEqual(len(d.field(w)), 696)
        for args in [(-1, 0, 1, 1), (0, -1, 1, 1), (0, 0, 2, 1), (0, 0, 1, 0)]:
            with self.assertRaises(ValueError):
                d.install(*args)

    def test_reference(self):
        for j, (first, second) in enumerate(d.WORDS):
            self.check(j % 3, j//3, first, second, "python")

    def test_observer_budget(self):
        x = d.install(0, 0, 10, 9)
        self.assertEqual(d.listen(x, 457)[1:], (None, None, None))
        self.assertEqual(d.listen(x, 458)[1:], (458, None, None))
        self.assertEqual(d.listen(x, 467)[1:], (458, None, None))
        result = d.listen(x, 510)[1:]
        self.assertEqual(d.listen(x, 509)[1:], (458, result[1], None))
        self.assertIsNotNone(result[2])

    def test_same_first_field(self):
        for first in d.FIRST:
            rows = (d.install(1, 5, first, second) for second in d.SECOND)
            self.assertEqual(len({d.sample(row, [(480, -600, 1080)])[1][0] for row in rows}), 1)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the longer native checks")
    def test_native(self):
        for i, a in product(range(4), range(8)):
            for pair in d.WORDS:
                self.check(i, a, *pair)
        for pair in d.WORDS:
            self.check(257, 43, *pair)
