"""Independent physical reads and one-cell cuts for the four-carry board."""
from itertools import product
import unittest

from research.track.spool.quad import (
    ADJUST, EAST, LEAD, TERMINAL, TILE, edit_cursor, header, lane, panel_rows, replay, tail, token,
)
from research.track.spool.second import transfer


class Quad(unittest.TestCase):
    def test_table_and_marks(self):
        states = [tuple(map(int, s)) for s in ("002212", "120022", "002210", "120021")]
        for q, u in enumerate(states):
            for shifts, block in ADJUST.items():
                self.assertEqual(transfer(u, block)[0], states[q ^ (2*shifts[q % 2])])
            for b in (0, 1):
                self.assertEqual(transfer(u, token(b))[0], states[(q+1-b) % 4])
                marks = lane(u, b)
                self.assertEqual(marks.literal, ((1-b, 0), (b, 0)))
                self.assertEqual(marks.first,
                                 (((1-b)*(1-q % 2), 0), (b*(1-q % 2), 0), (b*(q % 2), 0)))
                self.assertEqual(marks.second, tuple((int(i == 2*q+b), 0) for i in range(8)))

    def test_complete_small(self):
        for n in range(8):
            for seq in product("01", repeat=n):
                w = "".join(seq)
                h = header(w)[0]
                for payload in ("00", "01", "10", "11", "0101", "001011", "11110001"):
                    self.assertEqual(len(list(replay(payload, w))), 2*h+10)

    def test_cuts(self):
        # Independently vary the four or five selected literals.
        for n in (15, 19):
            m = (n+1)//4
            for seq in product("01", repeat=m):
                w = ["1"]*n
                w[2::4] = seq
                word = "".join(w)
                h, t, bits, _ = header(word)
                for payload in ("10", "11", "1001", "101100"):
                    trace = list(replay(payload, word))
                    rows, f, g = panel_rows(payload, t % 2, m, bits)
                    self.assertEqual((trace[-3][3][1], trace[-1][3][1]), (4*f, 4*g))
                    for j, row in enumerate(rows[:m]):
                        for second, high, flag in ((False, row.literal[0][0], f),
                                                   (True, row.first[0][0], g)):
                            if high:
                                self.assertEqual(edit_cursor(payload, word, j, second), 1-flag)
                            else:
                                with self.assertRaises(ValueError):
                                    edit_cursor(payload, word, j, second)

    def test_full_transfer_with_short_panels(self):
        # Nine panels retain both diagnostic taps. Scan every site here,
        # independently of the compression used on full-length banks.
        payload, word = "101100", "110111011101111"
        _, t, bits, _ = header(word)
        m, p = (t+1)//2, t % 2
        body = LEAD[p] + sum((TILE[b]*9 + tail(payload, p, j < m, b)
                              for j, b in enumerate(bits)), ()) + TERMINAL
        rows, f, g = panel_rows(payload, p, m, bits)
        self.assertEqual(transfer(EAST, body)[1][-41+12], g)
        middle = transfer(EAST[:5], body)[1]
        self.assertEqual(middle[-41+6], f)
        for j, row in enumerate(rows[:m]):
            for second, high, shift, state, target in (
                    (False, row.literal[0][0], 304*2+59, EAST[:5], 6),
                    (True, row.first[0][0], 304*8+24, EAST[5:], 12)):
                if high:
                    source = middle if second else body
                    i = 8+(304*9+76)*j+shift
                    self.assertEqual(source[i], 1)
                    altered = source[:i]+(0,)+source[i+1:]
                    self.assertEqual(transfer(state, altered)[1][-41+target],
                                     edit_cursor(payload, word, j, second))

    def test_distinct_carry(self):
        # Both inputs have first phase 0. The two retained zero lengths
        # give different second phases. No payload-indexed phase rule can
        # recover the second bit from the first phase alone.
        a = list(replay("1001", "111111111"))
        b = list(replay("1001", "110111011"))
        self.assertEqual(a[-3][3][1], b[-3][3][1])
        self.assertNotEqual(a[-1][3][1], b[-1][3][1])


if __name__ == "__main__":
    unittest.main()
