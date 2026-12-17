from itertools import product
import unittest

from research.compass_bell_seven_sound.rivet_abacus.compass_bell_aperture_seven_sound_rivet_abacus import (
    PROGRAM, board, date, first, place, replay, request, sender, source_tapes, spacing,
)


class Abacus(unittest.TestCase):
    def check(self, bits, word="1010010", flips=()):
        m = len(word)
        result = replay(bits, word, flips)
        self.assertEqual(result.tapes, source_tapes(bits, word, len(result.tapes), flips))
        self.assertEqual(result.tapes[7*m+3], "0"*bits.count("1")+"1"+"0"*m)
        self.assertEqual(len(result.probes), m+1)
        g = int(bits[0] != bits[1])
        for j, p in enumerate(result.probes):
            self.assertEqual((p.index, p.tick, p.site, p.before),
                             (j, request(m, j), place(m, j)+50, g))
            g ^= j in flips
            self.assertEqual(p.after, g)
            self.assertEqual(result.tapes[7*m+6+j], "0"*(m-j)+str(1-g))
        end = first(m)
        self.assertEqual(result.receiver.horizontal, end if g else None)
        self.assertEqual(result.receiver.vertical, end+19 if g else None)
        self.assertEqual(result.receiver.highs, tuple(range(4, end if g else end+27, 13)))
        if g:
            self.assertEqual(len(result.tapes), 8*m+8)
            self.assertEqual(result.tapes[-1], "")
        else:
            self.assertEqual(result.tapes[8*m+7:8*m+14],
                             ("001", "01", "1", "1", "001", "01", "1"))

    def test_ordinary(self):
        for bits in ("00", "01", "10", "11"):
            self.check(bits)

    def test_multiple_comparison_edits(self):
        self.check("10", "0011001", (0, 1, 2, 4, 7))
        self.check("11", "0000000", (0, 2, 4, 5, 6))
        self.check("00", "1111111", tuple(range(8)))
        self.check("01", "00001011001000", (1, 2, 3, 5, 6, 7, 9, 10, 12, 14))

    def test_one_pin_each(self):
        m = 7
        base = board("00", "0"*m)
        s = sender(m)
        for bits, word, site in (("10", "0"*m, s+11), ("01", "0"*m, s+17),
                                 ("00", "0001000", s+5+4*spacing(m))):
            other = board(bits, word)
            self.assertEqual((base.start, base.left, base.right),
                             (other.start, other.left, other.right))
            delta = int(base.data[::-1], 2) ^ int(other.data[::-1], 2)
            self.assertEqual(delta, 1 << (site-s-1))

    def test_source_and_schedule(self):
        for a, b in product("01", repeat=2):
            for choices in product("01", repeat=7):
                tape = a+b+"1"+"".join("0000"+u+str(1-int(u))+"0" for u in choices)
                states = list(PROGRAM.states(tape, 71))
                self.assertEqual(states[55][1], "0"*7+str(int(a == b)))
                self.assertEqual(states[63][1], "" if a != b else "001")
        for m in (7, 14, 21, 140):
            dates = [date(m, k) for k in range(8*m+25)]
            self.assertEqual(dates, sorted(set(dates)))
            self.assertEqual(dates[8*m+7], first(m))

    def test_invalid(self):
        for word in ("", "100", "00001002"):
            with self.assertRaises(ValueError):
                board("01", word)
        with self.assertRaises(ValueError):
            replay("11", "0000000", (8,))


if __name__ == "__main__":
    unittest.main()
