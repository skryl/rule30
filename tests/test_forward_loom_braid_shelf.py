import unittest

from research.forward_loom_braid.shelf.forward_loom_braid_shelf import board, first_return, record, replay
from research.general.recurrent.recurrent import _evolve


class TestBraidShelf(unittest.TestCase):
    def test_short_return(self):
        self.assertEqual(int(record(6, 1, 1)[::-1], 2), 1153558459)
        self.assertEqual(first_return(6, 1, 1), 512)
        self.assertEqual(_evolve(1153558459, 6144), 1153558459)
        row, steps = board()
        self.assertEqual(steps, 512)
        self.assertEqual((row.start, row.left, row.right), (-11286, "0", "0"))

    def test_ordinary(self):
        _, (first, old, fresh) = replay()
        self.assertEqual((first.time, first.origin, first.answer), (0, 0, 0))
        self.assertEqual((old.time, old.origin, old.answer), (6144, 6144, 0))
        self.assertEqual((fresh.time, fresh.origin, fresh.answer), (6144, -5120, 1))
        self.assertEqual(fresh.register, first.answer)

    def test_independent_rewrites(self):
        for v in ("00", "01", "10", "11"):
            _, (first, old, fresh) = replay(replace=v)
            self.assertEqual(old.answer, int(v[0]) ^ int(v[1]))
            self.assertEqual((first.answer, fresh.answer), (0, 1))

    def test_scalar(self):
        _, (first, old, fresh) = replay(12, 14, "001", backend="python")
        self.assertEqual((first.answer, old.answer, fresh.answer), (0, 0, 1))
        self.assertEqual(fresh.time, 1536)

    def test_invalid(self):
        for args in ((18, 7, "101"), (6, 7, "10")):
            with self.assertRaises(ValueError):
                replay(*args)
        with self.assertRaises(ValueError):
            replay(replace="0")


if __name__ == "__main__":
    unittest.main()
