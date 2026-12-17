from itertools import product
import unittest

from research.motor.loop import motor_loop
from research.motor.triple import motor_triple as m


class ThreeReturns(unittest.TestCase):
    def test_three_independent_inputs(self):
        for a, b, c in product(range(2), repeat=3):
            s = m.encode(a, b, c)
            for j, index in enumerate((0, 1, 28)):
                args = [a, b, c]
                args[j] ^= 1
                self.assertEqual(m.encode(*args) ^ s, 1 << index)

    def test_reversible_table(self):
        table = set()
        for a, b, c in product(range(2), repeat=3):
            row = m.replay(a, b, c)
            self.assertEqual(row.target, c ^ (a & (1-b)))
            self.assertEqual(row.zero_result, c ^ int(a == b == 0))
            self.assertEqual(row.resets, (True, True, True, bool(a | (1-b))))
            table.add((row.target, row.controls))
        self.assertEqual(len(table), 8)

    def test_edit_write(self):
        for a, b, c in product(range(2), repeat=3):
            s = m.replay(a, b, c, edit=(22, 113))
            self.assertEqual(s.target, 1 ^ c ^ (a & (1-b)))
            self.assertTrue(all(s.resets[:2]))

    def test_following_decision(self):
        for suffix in (0, 1, 0xADE83, (1 << 211)-1):
            actual = m.replay(0, 1, 1, suffix)
            trial = m.replay(0, 1, 1, suffix, edit=(45, 127))
            self.assertEqual(actual.resets, (True, True, True, False))
            self.assertEqual(trial.resets, (True,)*4)

    def test_arbitrary_suffix(self):
        for a, b, c in product(range(2), repeat=3):
            x = m.encode(a, b, c, (1 << 255) + 191)
            y = x
            for _ in range(3):
                self.assertTrue(motor_loop.enabled(y))
                y = motor_loop.payload(y)
            for _ in range(3):
                y = motor_loop.previous(y)
            self.assertEqual(x, y)
            m.replay(a, b, c, (1 << 255) + 191)

    def test_independent_reference(self):
        for edit in (None, (22, 113), (45, 127)):
            a = m.replay(0, 1, 1, 12345, edit=edit)
            b = m.replay(0, 1, 1, 12345, edit=edit, backend="python")
            self.assertEqual(a.resets, b.resets)
            self.assertEqual((a.target, a.zero_result), (b.target, b.zero_result))


if __name__ == "__main__":
    unittest.main()
