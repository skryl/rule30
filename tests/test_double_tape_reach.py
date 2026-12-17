import unittest

from research.double_tape.reach.double_tape_reach import checkpoints, reach, separation


class Reach(unittest.TestCase):
    def test_synchronous(self):
        positions, samples = separation(3)
        self.assertEqual(positions[0], (189, 188, 186, 183, 182, 180, 170))
        self.assertEqual(positions[1], (189, 188, 186, 183, 182, 180, 177))
        self.assertEqual([(e.tick, e.zero, e.positive) for e in samples],
                         [(16184, 1, 1), (1050424, 1, 0), (2084664, 1, 1)])

    def test_next_position(self):
        self.assertEqual(reach(7), (176, 3, 0, 0, 0))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            reach(6)
        with self.assertRaises(ValueError):
            checkpoints(180, 1)


if __name__ == "__main__":
    unittest.main()
