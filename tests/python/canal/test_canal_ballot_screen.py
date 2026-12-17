import unittest

from research.canal.ballot_screen.canal_ballot_screen import STAGES, boundary, crossing, project, replay, sharp


class BallotScreen(unittest.TestCase):
    def test_complete(self):
        peaks = [project(s, t) for s, t in zip(STAGES, STAGES[1:])]
        self.assertEqual(peaks, [23, 12, 21, 33])
        self.assertEqual(crossing(), 33)

    def test_local_and_transport(self):
        self.assertLessEqual(project((120, 43, STAGES[3][2]), (221, 1, 1)), 64)
        with self.assertRaises(AssertionError):
            project((120, 43, STAGES[3][2]), STAGES[4])
        sharp()

    def test_front(self):
        self.assertEqual([boundary(0, s) for s, _, _ in STAGES], [85, 67, 56, 44, 16])
        self.assertEqual(boundary(1, 221+129*13), 16)
        self.assertEqual(boundary(1, 221+129*14), -25)

    def test_fresh_changes(self):
        for n in (0, 1, 3):
            for seed in (0, 2, 17):
                result = replay(n, seed)
                self.assertEqual(result.alarm, 229+1677*n)
                self.assertEqual(result.words[-4:], ("01", "1", "0", ""))
                self.assertEqual(result.relays, 1+13*n)


if __name__ == "__main__":
    unittest.main()
