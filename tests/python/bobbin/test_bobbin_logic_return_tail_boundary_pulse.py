from itertools import product
from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pulse import (
    command, observe, operand, oracle, prepare,
)


class PulseProgramTest(TestCase):
    def test_nand(self):
        for a, b in product([0, 1], repeat=2):
            result = observe(prepare(a, str(b)), 1)
            self.assertEqual(result.accumulator, f'{a}{1-a*b}')
            self.assertEqual(result.active_low, str(1-b))

    def test_only_one_seed_bit(self):
        for w in ('', '1111111', '010010111'):
            left, right = (prepare(a, w) for a in (0, 1))
            self.assertEqual(len(left.data), 77+1599*len(w))
            self.assertEqual(left.start, right.start)
            self.assertEqual([left.start+j for j, bits in enumerate(zip(left.data, right.data))
                              if bits[0] != bits[1]], [-9])
            self.assertEqual(observe(left, len(w)).accumulator, oracle(0, w))
            self.assertEqual(observe(right, len(w)).accumulator, oracle(1, w))

    def test_late_command_is_used(self):
        w = '111111111111'
        deck = prepare(0, w)
        clean = observe(deck, len(w))
        for j in (0, 3, 7, 11):
            # The read is sampled before the diagnostic flip. All later
            # command levels invert. The fresh operand pins stay fixed.
            r = observe(deck, len(w), change=[j])
            self.assertEqual(r.accumulator, oracle(0, w, change=[j]))
            self.assertEqual(r.active_low, clean.active_low)
            self.assertEqual([i for i, bits in enumerate(zip(clean.accumulator, r.accumulator))
                              if bits[0] != bits[1]], list(range(j+1, len(w)+1)))

    def test_late_operand_is_used(self):
        w = '011011110'
        deck = prepare(1, w)
        for j in (0, 1, 3, 6):
            r = observe(deck, len(w), invert=[j])
            self.assertEqual(r.accumulator, oracle(1, w, invert=[j]))
            self.assertEqual(r.active_low, '100100001')
        self.assertEqual(command(2), (2168, -1106))
        self.assertEqual(operand(2), (2587, -1324))

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            prepare(0, '2')
        with self.assertRaises(ValueError):
            prepare(2, '11')
        with self.assertRaises(ValueError):
            observe(prepare(1, ''), 0, change=[0])
