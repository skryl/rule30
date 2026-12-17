import unittest

from research.double_tape_pent.debit.double_tape_pent_debit import bank
from research.double_tape.remote.double_tape_remote import WEST, WORD, debit, patch
from research.general.orbits.orbits import sample


class Remote(unittest.TestCase):
    def test_crest(self):
        self.assertEqual(len(WORD), 64)
        self.assertNotIn(WORD, WEST[::-1]*2)
        for s in range(5):
            board = patch((), s)
            self.assertEqual(board.row.start, 352)
            self.assertEqual(board.result(), s == 0)
            self.assertEqual(board.first(), 16478 if s == 0 else None)

    def test_zero_gap(self):
        a = patch(bank(0, [(2, 0)]))
        self.assertEqual(a.duration, 3939)
        self.assertEqual(a.date, 827297)
        self.assertEqual(a.first(), a.date)
        self.assertEqual(a.result(), True)
        self.assertEqual(a.result(flip=(1, a.station-1)), False)

    def test_width_and_distance(self):
        # This single command exceeds the earlier 9292-tick bound.
        a = patch(bank(0, [(2, 513)]))
        self.assertEqual(a.duration, 9582)
        self.assertEqual(a.date, 1989960)
        self.assertEqual(len(a.row.data), 241760)
        self.assertTrue(a.result())
        b = patch(bank(1, [(16, 0)]))
        self.assertFalse(b.result())
        self.assertEqual(b.duration, 9049)
        for s in (a, b):
            self.assertEqual(s.row.left, WEST)
            self.assertEqual(s.row.right, "0")
            self.assertGreater(s.row.start, 3)
            self.assertLessEqual(25*s.duration+2159, len(s.row.data))
            self.assertLessEqual(len(s.row.data), 25*s.duration+2259)

    def test_command(self):
        for x, y, positive in [(0, 0, True), (0, 0, False), (1, 0, True), (1, 1, True)]:
            a, pin = debit(x, y, positive=positive, xplan=[(2, 0)], yplan=[(2, 0)])
            self.assertEqual(pin, (3940, 238744))
            enabled = bool(x) == positive
            code = sample(a.row, [(pin[0], pin[1], 1)])[1][0]
            self.assertEqual(code, str(int(not enabled)))
            self.assertEqual(a.result(), enabled and y == 0)
            self.assertEqual(a.result(flip=pin), not enabled and y == 0)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            patch((), 5)
        with self.assertRaises(ValueError):
            debit(0, 1, yplan=[(3, 0)])


if __name__ == "__main__":
    unittest.main()
