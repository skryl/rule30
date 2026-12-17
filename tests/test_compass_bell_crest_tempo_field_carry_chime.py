import unittest

from research.tempo.field_carry_chime import compass_bell_crest_tempo_field_carry_chime as chime
from research.general.orbits.orbits import EXE
from research.quick.chime.quick_chime import reports
from research.general.rule30.rule30 import words
from research.watch_head.fork.watch_head_fork import PRELOAD


class ChimeTests(unittest.TestCase):
    def test_table(self):
        for word in words(5):
            turns = 30
            menu = chime.menu(chime.recur.literal(word), turns)
            self.assertEqual(menu, (word+"100"*turns)[:turns])
            data = chime.source(word, turns)
            for i, (t, a, b) in enumerate(data):
                self.assertEqual(b, int(menu[i]))
                self.assertEqual(a, menu[:i].count("0")%2)
                if i >= len(word) and (i-len(word))%3 == 0:
                    self.assertEqual(a, word.count("0")%2)
                    self.assertEqual(t-data[len(word)][0], 64*((i-len(word))//3))

    def test_dates(self):
        for i in range(5):
            for key in "01":
                word = "1"*(2*i)+"0"+key+"00"*(4-i)
                marks = [j for j, (_, a, b) in enumerate(chime.source(word, 20)) if a and b]
                self.assertEqual(marks, [2*i+1, 10, 13, 16, 19] if key == "1" else [])

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_oscillator(self):
        def differences(a, b):
            return [t for t, (u, v) in enumerate(zip(a.column, b.column, strict=True)) if u != v]
        base = chime.replay("0", 5, use_twin=True)
        dark = chime.replay("1", 5, use_twin=True)
        self.assertEqual(base.reports, (189740, 637403))
        self.assertEqual(dark.reports, ())
        self.assertEqual(tuple(reports(base.column)), (158449, 606112))
        self.assertEqual(tuple(reports(dark.column)), ())
        changes = [chime.PERIOD*j+i for j in range(5) for i in (9228, 9230, 9232)]
        self.assertEqual(differences(base, dark), changes)
        for a, b in ((1, 0), (0, 1), (1, 1)):
            alt = chime.replay("0", 5, use_twin=True, edit=(1, a, b))
            self.assertEqual(alt.reports, () if a != b else base.reports)
            self.assertEqual(tuple(reports(alt.column)), () if a != b else (158449, 606112))
            self.assertEqual(differences(base, alt), changes[3:] if a != b else [])
            self.assertEqual(alt.second[2], 2*149221+(1103 if a != b else 1101))
