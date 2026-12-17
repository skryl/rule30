from unittest import TestCase

from research.copper.prism.copper_prism import FLAG, compile_table, reduced, source, spell
from research.copper.twice.copper_twice import age
from research.general.rule30.rule30 import Program, words


class TestCopperPrism(TestCase):
    def test_live_positive_and_negative(self):
        p = Program(("001", "010", ""))
        a = source(p, 2, "010110", 32)
        b = source(p, 2, "010010", 32)
        self.assertEqual(a.first, 11)
        self.assertEqual(a.successful, (18, *range(25, 32)))
        self.assertEqual(a.raw[8*18:8*19], FLAG)
        self.assertIsNone(b.first)
        self.assertEqual(b.successful, ())
        self.assertEqual(len(b.raw), 8*32)

    def test_regeneration(self):
        r = source(Program(("11", "")), 1, "10", 15)
        self.assertEqual(r.first, 3)
        self.assertEqual(r.successful, (6, 9, 10, 11, 12))
        self.assertEqual(r.raw[8*9:8*11], FLAG*2)

    def test_empty(self):
        p = Program(("",))
        for w in ("", "00000"):
            r = source(p, 0, w, 22)
            self.assertIsNone(r.first)
            self.assertEqual(r.successful, ())
            self.assertEqual(r.raw, spell(w))

    def test_calendar(self):
        p = Program(("11", "", "010"))
        q = compile_table(p, 2)
        half = (sum(map(len, q.rules))+1)//2
        for w in words(3):
            r = source(p, 2, w, 20)
            for j, tick in enumerate(r.stamps):
                elapsed = tick >> (half.bit_length()+half)
                a = (age(0, spell(w)) + elapsed) >> (8*j+4)
                self.assertEqual(a % 4, 3 if j in r.successful else 1)

    def test_nested_strips(self):
        for w in words(2):
            history = ["11", "00", "1", "", "0", "10", "11", w]
            self.assertEqual(reduced(w, history), "1011011"+(w+"1")[0])

    def test_validation(self):
        with self.assertRaises(ValueError):
            source(Program(("1",)), 1, "", 5)
        with self.assertRaises(ValueError):
            reduced("", ["0"]*11)
