import unittest
from itertools import product

from research.double_tape_pent.overview.double_tape_pent import table
from research.double_tape_pent.serial_add.double_tape_pent_serial_add import ENTER, EXIT, Word, compare, replay
from research.double_tape.remote.double_tape_remote import patch


class SerialAddTest(unittest.TestCase):
    def test_every_column(self):
        seen = set()
        for x, y, q in product(range(2), range(2), range(3)):
            word = Word(x, y, 1)
            normal = replay(word, q)
            seen.add(normal.columns[0].packet)
            for edit in (None, 0, 1):
                data = replay(word, q, edit=edit, left="011", right="101")
                w = (x ^ (edit == 0)) + (q == 1)
                z = (w % 2)+(y ^ (edit == 1))+(q == 2)
                self.assertEqual(data.first, normal.first)
                self.assertEqual(data.saved, w % 2)
                self.assertEqual(data.second, z % 2)
                self.assertEqual(data.phase, EXIT[w//2+2*(z//2)])
                if edit == 0:
                    self.assertNotEqual(normal.columns[0].second, data.columns[0].second)
        self.assertEqual(seen, set(range(5)))

    def test_many_columns(self):
        for x, y, n, g, h in ((0, 0, 0, 4, 4), (31, 23, 5, 48, 8),
                              (49152, 43212, 16, 4, 4), (5, 18, 6, 272, 624)):
            word = Word(x, y, n, g, h)
            for q in range(3):
                data = replay(word, q)
                cx, a = divmod(x+(q == 1), 1 << n)
                cy, b = divmod(a+y+(q == 2), 1 << n)
                self.assertEqual((data.first, data.saved, data.second), (a, a, b))
                self.assertEqual(data.phase, EXIT[cx+2*cy])

    def test_interventions(self):
        x, y, n = 23, 27, 6
        word = Word(x, y, n, 20, 48)
        normal = replay(word)
        for i in range(n):
            for j in range(2):
                data = replay(word, edit=2*i+j)
                ref = replay(Word(x ^ ((1-j) << i), y ^ (j << i), n))
                self.assertEqual((data.saved, data.second, data.phase),
                                 (ref.saved, ref.second, ref.phase))
                self.assertEqual(normal.columns[:i], data.columns[:i])
                self.assertEqual(ref.columns[i+1:], data.columns[i+1:])
                if not j:
                    self.assertNotEqual(normal.columns[i].second, data.columns[i].second)

    def test_comparison(self):
        for x, y in ((0, 0), (0, 1), (12, 0), (18, 18), (512, 513), (1007, 712)):
            p = compare(x, y)
            data = replay(p)
            self.assertEqual(data.first, x+1)
            self.assertEqual(data.second, (x-y) % (1 << p.width))
            self.assertEqual(data.phase, 0 if x >= y else 3)

    def test_alarm_and_branch(self):
        p = compare(0, 1, width=2)
        for program in ([p], [p, table((3, 1, 1, 1, 1)), Word(0, 3, 2)]):
            board = patch(program, ENTER[1])
            flip = next(p.contacts(station=board.station))
            self.assertFalse(board.result())
            self.assertTrue(board.result(flip=flip))
            self.assertEqual(program[0].period, 7768)
            self.assertLessEqual(len(board.row.data), 25*board.duration+2259)

    def test_invalid(self):
        for args in ((2, 0, 1), (0, -1, 1), (1, 1, 1, 3), (1, 1, 1, 4, 6)):
            with self.assertRaises(ValueError):
                Word(*args)
        with self.assertRaises(ValueError):
            compare(7, 5, width=3)
        with self.assertRaises(ValueError):
            replay(Word(0, 1, 1), edit=2)


if __name__ == "__main__":
    unittest.main()
