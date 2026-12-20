"""Read actual append cells, including both independently edited controls."""

import itertools
import unittest

from research.track.spool import quotient_ink as q


class Ink(unittest.TestCase):
    def test_schedule(self):
        for word in map("".join, itertools.product("01", repeat=3)):
            src = q.commands(word)
            self.assertEqual(q.tag(src, 0, len(src)), (word, 2))
            code = q.code(word)
            self.assertEqual(q.bank.width(code), 529995)
            self.assertEqual(q.bank.age(code), 5862)
            t = 399306 + 680*int(word[1]) + 1088*int(word[2])
            self.assertEqual(q.bank.contact(code), t)
            self.assertEqual(q.change(word, word[:2], t), [])
            self.assertEqual(q.change(word, word[:2].translate(str.maketrans("01","10")), t),
                             [(t, t+8), (t, t-5)])

    def test_bad_input(self):
        for word in ("", "1", "10", "1010", "1x0"):
            with self.assertRaises(ValueError):
                q.code(word)
        with self.assertRaises(ValueError):
            q.change("101", "1", 50)

    def test_all_local_edits(self):
        # Check the two truth tables on each of the 16 altered neighborhoods.
        for a, b, e, f in itertools.product((0, 1), repeat=4):
            east = (0x1DCE690, 0x5E47B92B1CF92790)[a]
            x = (east << 10) | (0x242 + 32*b)
            self.assertEqual((x >> 18 & 1, x >> 5 & 1, x & 17), (a, b, 0))
            x ^= ((a ^ e) << 18) | ((b ^ f) << 5)
            for _ in range(13):
                x ^= x >> 1 | x >> 2
            self.assertEqual((x & 1, x >> 4 & 1), (e | f, e & f))

    @unittest.skipUnless(q.EXE.is_file(), "build orbit_fast to run entire rows")
    def test_eight_rows(self):
        for word in map("".join, itertools.product("01", repeat=3)):
            r = q.replay(word)
            src = q.commands(word)
            self.assertEqual((r.before, r.blank, r.tail), (word, "00", word[2]))
            self.assertEqual((r.after, 0), q.tag(src, 0, len(src)+2))

    @unittest.skipUnless(q.EXE.is_file(), "build orbit_fast to run entire rows")
    def test_edited_rows(self):
        for word, heads in (("001", "10"), ("010", "11"), ("110", "00"), ("101", "01")):
            r = q.replay(word, heads)
            self.assertEqual((r.before, r.tail), (word, word[2]))
            self.assertEqual((r.after, 0), q.tag(heads+word[2], 2, 2))
