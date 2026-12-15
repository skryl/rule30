import unittest

import forward_loom_pair as pair
from forward_loom_switch import build, evaluate
from rule30 import words


class PairTest(unittest.TestCase):
    def test_all_short_sources(self):
        for word in words(9):
            ops = build(pair.commands(word))
            self.assertEqual(len(ops), 8*len(word))
            self.assertEqual(evaluate(ops, pair.initial(word)) == 0, pair.reference(word))

    def test_history(self):
        for bits in words(7):
            word = pair.tape(bits)
            due = len(word)+2*bits.count("1")
            trace = list(pair.PROGRAM.states(word, due+6))
            self.assertEqual(trace[due], (2*(bits.count("1")%2), "11"))
            if bits.count("1")%2 == 0:
                self.assertEqual(trace[due+2], (2, "0011"))
                self.assertEqual(trace[due+2], trace[due+6])
            self.assertEqual(pair.reference(word), bits.count("1")%2 == 1)

    def test_live_register(self):
        for bits, edit in [("", 0), ("1", None), ("10", 1)]:
            word = pair.tape(bits)
            _, trace, _ = pair.replay(word, edit=edit, full=False)
            expected = (bits.count("1")%2 == 1) ^ (edit is not None)
            self.assertEqual(trace[-1] == 0, expected)

    def test_alarm(self):
        self.assertEqual(pair.replay("")[2], None)
        self.assertEqual(pair.replay("0")[2], None)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            pair.commands("?")
        with self.assertRaises(ValueError):
            pair.replay("1000", edit=0, full=False)
