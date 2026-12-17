import unittest

from research.general.coupled.coupled import DOWN, SWING, UP, check, compare, run, step


class TestCoupled(unittest.TestCase):
    def test_counter(self):
        for op in (DOWN, UP, SWING):
            check(op)
            for x in range(4):
                for y in range(4):
                    a, b = step(op, x, y)
                    self.assertEqual(a, (x-1) % 4)
                    delta = (1 if op == UP else -1) if x == 0 else int(op == SWING and x == 2)
                    self.assertEqual(b, (y+delta) % 4)

    def test_recurrence(self):
        for op in [DOWN, UP, SWING, 0, 0xabc, 0xfff]:
            rows = list(run(op, 0, 2, 16))
            self.assertEqual(rows[0][1:], rows[16][1:])
        self.assertEqual([y for _, _, y, _ in run(SWING, 0, 0, 4)], [0, 3, 3, 0, 0])

    def test_second_update(self):
        for y in range(4):
            for t, old, new in compare(y, 4):
                self.assertEqual(t % 4096, 3072)
                self.assertNotEqual(old >> 1, new >> 1)
