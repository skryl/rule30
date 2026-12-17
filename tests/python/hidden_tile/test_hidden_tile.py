import unittest

from research.hidden_tile.overview.hidden_tile import MARKER, WORDS, install, replay
from research.general.rule30.rule30 import Row


class HiddenTileTest(unittest.TestCase):
    def test_idle_braid(self):
        # Check the full 17-tick clock on several mixed infinite rows.
        for labels in ("0", "1", "001", "01011", "101001"):
            word = "".join(WORDS[int(b)] for b in labels)
            row = Row("", 0, word[::-1], word)
            last = list(row.cone(17, 16 + len(word), 17))[-1]
            self.assertEqual(last, tuple(map(int, word)))

    def test_only_three_input_sites(self):
        for m in (1, 2, 11):
            rows = [install(m, a, b) for a, b in ((0, 0), (1, 0), (0, 1), (1, 1))]
            base = rows[0]
            self.assertEqual((base.start, len(base.data)), (-272 * m - 136, 282 * m + 158))
            for row in rows:
                self.assertEqual((row.start, row.left, row.right), (base.start, "10", WORDS[0]))
            def differences(row):
                return {base.start + j for j, (x, y) in enumerate(zip(base.data, row.data, strict=True))
                        if x != y}
            launch = {10 * m + 7}
            label = {-68 * m - 6, -68 * m - 5}
            self.assertEqual(list(map(differences, rows)), [set(), launch, label, launch | label])

    def test_truth_table_and_scalar_cones(self):
        for m in (1, 3):
            _, records = replay(m, 80, scalar=True)
            self.assertEqual([r.hits for r in records], [(), (), (), (68 * m + 32,)])
            self.assertEqual([r.contact for r in records], ["1111110"] * 3 + [MARKER])

    def test_longer_transit(self):
        _, records = replay(13, 256, backend="python")
        self.assertEqual(records[-1].hits, (916,))

    def test_bad_parameters(self):
        for args in ((0, 0, 0), (1, 2, 1), (2, 1, -1)):
            with self.assertRaises(ValueError):
                install(*args)
        with self.assertRaises(ValueError):
            replay(1, -1)
