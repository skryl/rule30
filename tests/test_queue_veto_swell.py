import unittest
from itertools import product

from research.queue_veto.swell.queue_veto_swell import PAIRS, board, data, replay, source, taps
from research.general.tide_watch.tide_watch import MARK, TONE


class Swell(unittest.TestCase):
    def test_installation(self):
        for a, b in PAIRS:
            x = board(a, b)
            self.assertEqual((x.start, len(x.data), len(x.left), x.right), (0, 40, 143, "0"))
            self.assertEqual(x.data[:8], "01011000")
            self.assertEqual((x.data[36], x.data[26]), (str(a), str(b)))
            self.assertEqual(taps(data(a, b)), (38, 36, 35, 33, 32))
        self.assertFalse(data(0, 0) ^ data(1, 0) ^ data(0, 1) ^ data(1, 1))

    def test_source(self):
        for (a, b), (i, j) in product(PAIRS, PAIRS):
            expected = {(0, 0): 3, (0, 1): None, (1, 0): 4, (1, 1): 5}
            self.assertEqual(source(a, b, i, j), expected[a ^ i, b ^ j])

    def test_vertical(self):
        dates = iter([244, None, 332, 332, None, 420, 354, 354,
                      200, 200, 222, None, 354, 354, None, 200])
        for (a, b), (i, j) in product(PAIRS, PAIRS):
            _, first, second, result, column = replay(a, b, i, j)
            self.assertEqual(first, (17, 53))
            if not (a ^ i):
                self.assertEqual(second, (33, 68))
            else:
                self.assertEqual(second, (65, 100))
            self.assertEqual(result, next(dates))
            start = result if result is not None else len(column)
            self.assertEqual(column[:start], (TONE*30)[:start])
            if result is not None:
                self.assertEqual(column[result-5:result+1], MARK)
                self.assertEqual(column.find(MARK), result-5)


if __name__ == "__main__":
    unittest.main()
