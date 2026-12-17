import unittest

from research.forward_loom.empty import forward_loom_empty as empty
from research.forward_loom.pair import forward_loom_pair as pair
from research.forward_loom.switch.forward_loom_switch import build, evaluate
from research.general.rule30.rule30 import words


class EmptyTest(unittest.TestCase):
    def test_exhaustion(self):
        for word in words(9):
            ops = build(empty.commands(word))
            self.assertEqual(len(ops), 8*len(word)+8)
            self.assertEqual(evaluate(ops, empty.initial(word)) == 0, empty.reference(word))

    def test_both_conventions(self):
        cases = {"": (False, True), "001": (True, True), "0100": (False, False),
                 "0110": (True, False)}
        for word, answers in cases.items():
            self.assertEqual((pair.reference(word), empty.reference(word)), answers)

    def test_source_boundaries(self):
        for bits in words(6):
            word = empty.tape(bits)
            source = list(empty.PROGRAM.states(word, len(word)+2*len(bits)+6))
            self.assertEqual(empty.reference(word), bits.count("1")%2 == 1)
            for i in range(len(bits)+1):
                k = bits[:i].count("1")
                j = bits[i:].count("1")
                self.assertEqual(source[len(word)+2+2*k], (2-2*(k%2), "00"*j+"0011"))

    def test_register(self):
        for bits, edit in [("", 0), ("1", 1), ("0", 0), ("10", None)]:
            word = empty.tape(bits)
            _, trace, _ = empty.replay(word, edit=edit, full=False)
            expected = (bits.count("1")%2 == 1) ^ (edit is not None)
            self.assertEqual(trace[-1] == 0, expected)
            for i in range((len(bits) if edit is None else edit)+1):
                self.assertEqual(trace[len(word)+5+4*i], 2-bits[:i].count("1")%2)

    def test_empty_alarm(self):
        self.assertEqual(empty.replay("")[2], 43488)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            empty.commands("x")
        with self.assertRaises(ValueError):
            empty.replay("0000", edit=0)
