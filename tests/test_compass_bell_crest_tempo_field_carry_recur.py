import unittest

from research.tempo.field_carry_recur import compass_bell_crest_tempo_field_carry_recur as recur
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words
from research.watch_head.fork.watch_head_fork import PRELOAD


class RecurTests(unittest.TestCase):
    def test_source(self):
        for word in words(5):
            tape = recur.literal(word)
            self.assertEqual(recur.menu(tape, 10), word.ljust(10, "0"))
            data = recur.source(word, 36)
            for i, (t, a, b) in enumerate(data):
                self.assertEqual(b, int((word+"0"*36)[i]))
                self.assertEqual(a, (i-word[:i].count("1"))%2)
                self.assertEqual(t, 96*len(word)+72+16*(i+word[:i].count("1")))

    def test_dates(self):
        for i in range(6):
            for key in "01":
                word = "1"*i+"0"+key+"0"*(5-i)
                marks = [t+1 for t, a, b in recur.source(word, 20) if a and b]
                self.assertEqual(marks, [96*7+72+32*i+17] if key == "1" else [])

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_causal(self):
        for edit, hits, selectors in ((None, (189740,), "011"), ((1, 1, 0), (), "010"),
                                      ((1, 0, 1), (), "010"), ((1, 1, 1), (189740,), "011")):
            r = recur.replay("01", 3, edit=edit)
            self.assertEqual((r.reports, r.selectors), (hits, selectors))
            self.assertEqual(r.second[1], 150322)
            self.assertEqual(r.second[2], 2*149221+(1101 if hits else 1103))
