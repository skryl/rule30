import unittest
from itertools import product

from research.bobbin.logic_reel.bobbin_logic_reel import (
    EAST, JOIN, JOIN_EXIT, MASKS, OTHER, PATH, SPLIT, SPLIT_EXIT, WEST,
    drive, pair, predicates, replay, send, steer,
)


class ReelTests(unittest.TestCase):
    def test_each_arm_controls_the_other(self):
        self.assertEqual(drive(PATH, WEST), (OTHER, (1,)*3 + WEST))
        self.assertEqual(drive(OTHER, EAST), (PATH, (2,)*3 + EAST))
        self.assertEqual(len(WEST) + len(EAST), 301)

    def test_shared_bank(self):
        data = [(0, 0), (23, 7), (1, 99)]
        bank = sum((pair(x, y) for x, y in data), ())
        for k in range(6):
            self.assertEqual(drive(PATH*k, bank), (
                PATH*k, sum((pair(x+3*k, y+3*k) for x, y in data), ())))

    def test_release_pair(self):
        for m, n in product((0, 1, 15), (0, 2, 22)):
            self.assertEqual(drive(SPLIT, pair(m, n)), (SPLIT_EXIT, (0,)*(m+1) + (2,)*(n+1)))
            self.assertEqual(drive(JOIN, pair(m, n)), (JOIN_EXIT, (2,)*(m+n+2)))

    def test_all_160_mask_cases(self):
        self.assertEqual(list(predicates()), list(range(32)))
        for word in MASKS:
            self.assertLessEqual(len(word), 9)
            self.assertEqual(send(4, steer(word)), (0, word))

    def test_binary_branch_after_a_fresh_round(self):
        stop = replay(1, 2, 1, 2)
        grow = replay(1, 2, 0, 2)
        self.assertEqual((stop.empty, grow.empty), (True, False))
        self.assertEqual((stop.selected_phase, grow.selected_phase), (1, 0))
        self.assertEqual(stop.branch_word, grow.branch_word)
        self.assertEqual(stop.input_bits - grow.input_bits, 30)

    def test_empty_lanes_still_produce_a_choice(self):
        # Two rounds with no installed pulses. Delete a fresh first-round
        # high, let the second round run, then see a different verdict.
        base = replay(2, 16, 0, 0)
        edit = replay(2, 16, 0, 0, erase=1)
        self.assertEqual((base.selected_phase, edit.selected_phase), (4, 3))
        self.assertEqual((base.empty, edit.empty), (True, False))
        self.assertEqual(base.branch_word, edit.branch_word)

    def test_invalid_operands(self):
        for args in ((-1, 1, 0, 0), (0, 32, 0, 0), (0, 1, -1, 0), (0, 1, 0, -1)):
            with self.assertRaises(ValueError):
                replay(*args)


if __name__ == "__main__":
    unittest.main()
