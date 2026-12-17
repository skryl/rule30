import unittest
from itertools import product

from research.double_tape.control.double_tape_control import driver


class Control(unittest.TestCase):
    def test_free_target(self):
        for v, target in product(range(2), repeat=2):
            row, = driver(v, target, 1)
            self.assertEqual((row.before, row.after), (1+2*v, 2*v))
            self.assertEqual((row.zero, row.old_target, row.new_target),
                             (1-v, target, target ^ v))

    def test_select(self):
        rows = driver(0, 1, 3, switch=1)
        self.assertEqual([r.before for r in rows], [1, 3, 3])
        self.assertEqual([r.new_target for r in rows], [1, 0, 1])

    def test_bounds(self):
        with self.assertRaises(ValueError):
            driver(0, 2, 1)
        with self.assertRaises(ValueError):
            driver(0, 1, 1, switch=1)


if __name__ == "__main__":
    unittest.main()
