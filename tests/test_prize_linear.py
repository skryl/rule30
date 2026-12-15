import unittest
from dataclasses import replace

from prize_linear import center_word, generator, recurrence
from rule30 import Row, words


def minimal_order(bits):
    """Exhaust all tap sets on short words without using packed arithmetic."""
    for d in range(len(bits) + 1):
        for mask in range(1 << d):
            taps = [j for j in range(d) if (mask >> j) & 1]
            if all(sum(int(bits[k+j]) for j in taps) % 2 == int(bits[k+d])
                   for k in range(len(bits) - d)):
                return d


def minimal_states(bits):
    """Enumerate a path of states followed by one transition back."""
    for m in range(1, len(bits) + 1):
        for i in range(m):
            if all(bits[t] == bits[i + (t-m) % (m-i)] for t in range(m, len(bits))):
                return m


class PrizeLinear(unittest.TestCase):
    def test_all_short_words(self):
        for word in words(7):
            if not word:
                continue
            with self.subTest(word=word):
                linear = recurrence(word)
                machine = generator(word)
                self.assertTrue(linear.verify(word))
                self.assertTrue(machine.verify(word))
                self.assertEqual(linear.order, minimal_order(word))
                self.assertEqual(machine.states, minimal_states(word))

    def test_center(self):
        word = center_word(1024)
        self.assertEqual(word[:80], "".join(str(b) for b, in Row("1").cone(0, 0, 79)))
        linear = recurrence(word)
        machine = generator(word)
        self.assertTrue(linear.verify(word))
        self.assertTrue(machine.verify(word))
        self.assertEqual((linear.order, linear.witness.bit_length()), (513, 506))
        self.assertEqual((machine.states, machine.return_to), (1014, 965))
        self.assertEqual(word[machine.states - 1:], "01001000100")

    def test_reject_bad_certificates(self):
        word = center_word(1024)
        linear = recurrence(word)
        machine = generator(word)
        self.assertFalse(replace(linear, taps=linear.taps ^ 1).verify(word))
        self.assertFalse(replace(linear, witness=linear.witness ^ 1).verify(word))
        self.assertFalse(replace(linear, witness=1 << len(word)).verify(word))
        self.assertFalse(replace(linear, order=-1).verify(word))
        self.assertFalse(replace(machine, states=machine.states + 1).verify(word))
        self.assertFalse(replace(machine, return_to=0).verify(word))
        self.assertFalse(replace(machine, return_to=machine.states).verify(word))

    def test_invalid_input(self):
        with self.assertRaises(ValueError):
            center_word(0)
        for fn in recurrence, generator:
            for word in "", "120":
                with self.assertRaises(ValueError):
                    fn(word)
