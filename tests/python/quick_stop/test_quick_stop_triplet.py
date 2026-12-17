import unittest
from itertools import product

from research.quick_stop.triplet.quick_stop_triplet import WORDS, encode, replay


class TripletTests(unittest.TestCase):
    def test_domain(self):
        self.assertEqual(set(WORDS), {"".join(bits) for n in range(4)
                                      for bits in product("01", repeat=n)})
        for word in WORDS:
            row = encode(word)
            self.assertEqual((row.start, len(row.data)), (-4, 55))
            if len(word) == 3:
                self.assertEqual("".join(row.data[j+4] for j in (23, 22, 19)), word)
        with self.assertRaises(ValueError):
            encode("1010")
        with self.assertRaises(ValueError):
            replay("01", edit=22)

    def test_alarm(self):
        for w in WORDS:
            expected = None if w in ("01", "11") else (76 if len(w) == 3 and w[1] == "1"
                                                       else 11*len(w)+21)
            self.assertEqual(replay(w, 2, "python").report, expected)
            self.assertEqual(replay(w, 15).report, expected)

    def test_loop(self):
        for w in ("01", "11"):
            r = replay(w, 100)
            self.assertEqual(r.tapes[1:101], ("1", "01")*50)
            self.assertEqual(r.writes[:50], tuple(range(11, 1100, 22)))

    def test_middle(self):
        for a in "01":
            self.assertEqual(WORDS[a+"00"] ^ WORDS[a+"01"], 1 << 18)
        self.assertEqual(replay("001", edit=22).tapes, ("001", "00", "0", ""))
        self.assertEqual(replay("000", edit=22).tapes, ("000", "01", "1", ""))

    def test_write(self):
        for a, c in product("01", repeat=2):
            w = a+"1"+c
            self.assertEqual(replay(w).tapes, (w, "1"+c, c+"01", "01", "1", ""))
            for site in ((23,) if c == "0" else (11, 24)):
                r = replay(w, edit=site)
                self.assertEqual(r.report, 54)
                self.assertEqual(r.writes, ())
                self.assertEqual(r.tapes[2:], (c, ""))
