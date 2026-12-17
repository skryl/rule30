import unittest

from research.coupler.cell.coupler_cell import BOARD, board
from research.coupler.drive.coupler_drive import CANDIDATES, WEST, extend, initial, obstruction
from research.general.orbits.orbits import sample


class DriveTests(unittest.TestCase):
    def test_screen(self):
        self.assertEqual(tuple(obstruction(p) for p in CANDIDATES),
                         (40, 28, None, 68, 30, None, 34))

    def test_actual_columns(self):
        x = board(BOARD)
        _, data = sample(x, [(t, x.start+9, 2) for t in range(44)])
        for start in (0, 22):
            low, sample_word = (sum(int(data[start+t][j]) << t
                                    for t in range(22)) for j in range(2))
            self.assertEqual(low, WEST)
            self.assertEqual(sample_word, 0x297054)
        graph = initial(sample_word)
        for _ in range(12):
            graph = extend(graph)
            self.assertGreaterEqual(len(graph), 22)
