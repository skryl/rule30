import unittest

from research.general.grid_revisit import grid_revisit_visit_quad_toggle as toggle
from research.general.orbits.orbits import EXE


class ToggleTest(unittest.TestCase):
    def test_one_cell_join(self):
        x, y = map(toggle.install, range(2))
        self.assertEqual((x.start, len(x.data), len(x.left), len(x.right)), (-35, 36, 152, 20))
        self.assertEqual([i for i in range(-448, 320) if x[i] != y[i]], [-29])
        with self.assertRaises(ValueError):
            toggle.install(2)

    def test_increment_and_two_separate_writes(self):
        for edit in (None, (1, 3), (8, 2), (8, 4), (8, 6), (9, 7)):
            t = 64 if EXE.is_file() else 12
            engine, visits = toggle.replay(t, edit=edit)
            if EXE.is_file():
                self.assertNotEqual(engine, "python")
            self.assertEqual(len(visits), t+1)
            for j, row in enumerate(visits):
                small = j if edit is None or j <= edit[0] else j-edit[0]+edit[1]
                self.assertEqual(row, toggle.Visit(j, j % 2, j % 2, small % 8, j, 0))

    def test_reference(self):
        for edit in (None, (1, 5)):
            slow, visits = toggle.replay(3, edit=edit, backend="python")
            self.assertEqual(slow, "python")
            self.assertEqual(visits, toggle.replay(3, edit=edit)[1])

    def test_invalid_edits(self):
        for edit in ((0, 0), (1, 9), (6, 3), (8, 8), (9, 0), (20, 2)):
            with self.assertRaises(ValueError):
                toggle.replay(16, edit=edit)


if __name__ == "__main__":
    unittest.main()
