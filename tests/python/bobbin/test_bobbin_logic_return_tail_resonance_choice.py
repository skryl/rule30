import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_choice import (
    PACKETS, State, digits, replay, table,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE


class ChoiceTest(unittest.TestCase):
    def test_gap(self):
        first = digits('40010111')
        second = digits('00103132111')
        for i, word in enumerate(PACKETS):
            self.assertEqual(drive(first, digits(word)), (first, (i,)))
            self.assertEqual(drive(second, digits(word)), (second, ()))

    def test_live(self):
        for bit, n, total, count, tag, state in (
            (0, 5, 8939724, 46438585, 0, State(4, (0, 2, 2, 2))),
            (0, 6, 8939729, 46445470, 1, State(1, (4, 2, 2, 2))),
            (1, 6, 8939729, 83711600, None, State(1, (2,)*9)),
        ):
            out = replay(('0', '4'), '', 0, bit, n, 3)
            self.assertEqual(out, (total, 8665553, count, tag, state))

    def test_table(self):
        programs = (('', '1'), ('11', '111'))
        for a in (0, 1):
            for b in (0, 1):
                bits, elapsed, selector, result = table(programs, 0, (0, 0), 5+a, 5+b)
                self.assertEqual(selector, (a, b))
                self.assertEqual(bits, 101829911859+5*(a+b))
                original = programs[a][b]
                self.assertEqual(elapsed % 5, len(original) % 5)
                self.assertEqual(result, ''.join(TABLE[i % 5] for i, c in enumerate(original)
                                                 if c == '1'))

    def test_adaptive_offset(self):
        programs = (('1', ''), ('', '01'))
        for a in (0, 1):
            _, _, selector, result = table(programs, 1, (0, 1), 4+a, 5)
            self.assertEqual(selector, (a, a))
            self.assertEqual(result, TABLE[a])

    def test_validation(self):
        with self.assertRaises(ValueError):
            table((('', ''), ('', '')), 0, (0, 0), 3, 5)
        with self.assertRaises(ValueError):
            replay(('', ''), '', 0, 0, 4, 2)


if __name__ == '__main__':
    unittest.main()
