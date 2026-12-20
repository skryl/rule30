"""Generated two-letter controls read by the existing eight-rule decoder."""

import itertools
import unittest

from research.general.orbits.orbits import EXE, sample
from research.track.spool import spindle as s
from research.track.spool import spindle_burst as b
from research.track.spool import spindle_duet as d
from research.track.spool import spindle_rank as rank
from tests.python.track.test_track_spool_spindle_burst import source
from tests.python.track.test_track_spool_spindle_rank import serial, source as two_commands


class Duet(unittest.TestCase):
    def test_stock(self):
        for j in range(5):
            program = tuple(d.parts("1010", 2, j, 4, None))
            self.assertEqual(b.compile_parts(program), serial(program))
        stem, cycle = d.repeating_stock()
        self.assertEqual((len(stem), len(cycle)), (109917, 57946))
        self.assertEqual(b.compile_parts((d.CLOCK,)*24), stem[:24*30][::-1])

    def test_independent(self):
        for k in (0, 1, 9):
            p, word = "1011", "000000"
            base, size = d.layout(word, word, p, k)
            for i in range(len(word)):
                alt = word[:i]+"1"+word[i+1:]
                j = d.initial(p, 2, k, size, i)
                for a, u, off in ((alt, word, 6), (word, alt, 14)):
                    row, _ = d.layout(a, u, p, k)
                    self.assertEqual(row.start, base.start)
                    self.assertEqual([m+row.start for m, (x, y) in
                                      enumerate(zip(row.data, base.data)) if x != y],
                                     [j+off, j+off+1])

    def test_witness(self):
        for k in (1, 2):
            east = str(1-k % 2)*5
            for edit, word in ((None, "00000"), (2, "00100")):
                _, _, bits, rows = d.replay("11111", east, "101", k, "python", edit=edit)
                self.assertEqual(bits, "11111")
                self.assertEqual(list(b.epochs(1, rows)), list(source(word, "101")))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_live_clock(self):
        for a, u in itertools.product("01", repeat=2):
            row = d.endless(a, u)
            # The last window depends on the second traversal of the period.
            times = [0, 1, 2, 3, 4, 3664, 3665, 5596, 5597]
            _, raw = sample(row, ((18*i, -12*i, 16) for i in times))
            for i, pair in zip(times, raw):
                v = str(int(u) ^ (i % 2)) if i == 0 or a == "1" else "0"
                self.assertEqual(pair, d.byte(a)+d.byte(v))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_pair_commands(self):
        for west, east in (("0011", "0101"), ("011100010", "100101110"),
                           ("101111111110", "110010110101")):
            for payload in ("", "0101"):
                for k in (0, 1, 2, 15):
                    for edit in (None, 0, 2):
                        _, clocks, bits, rows = d.replay(west, east, payload, k, edit=edit)
                        v = east
                        for t, stage in enumerate(clocks):
                            if t:
                                v = "".join(str(int(a == "1" and u == "0"))
                                            for a, u in zip(west, v))
                            self.assertEqual(stage, [d.byte(a)+d.byte(u) for a, u in zip(west, v)])
                        self.assertEqual(bits, v)
                        word = "".join(str(int(a == "0" or (int(u) ^ (i == edit)) == 0))
                                       for i, (a, u) in enumerate(zip(west, v)))
                        self.assertEqual(list(b.epochs(s.depth(len(word)), rows)),
                                         list(source(word, payload)))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_rank(self):
        payload, widths = "1010", [1]
        for mark, k in itertools.product((0, 1), (2, 3)):
            word = rank.input_word(widths, [mark])
            n, t = rank.check(payload, widths, word)
            east = "".join(str(int(x) ^ 1 ^ (k % 2)) for x in word)
            _, _, _, rows = d.replay("1"*len(word), east, payload, k, widths=widths)
            self.assertEqual(list(rank.epochs(payload, n, t, rows)),
                             list(two_commands(word, payload, 2*n+2*t+4)))

    def test_bad(self):
        for a, u, k in (("1", "00", 1), ("", "", 0), ("1", "1", -1)):
            with self.assertRaises(ValueError):
                d.layout(a, u, "10", k)
        for edit in (-1, 3):
            with self.assertRaises(ValueError):
                d.replay("101", "001", "", 2, edit=edit)


if __name__ == "__main__":
    unittest.main()
