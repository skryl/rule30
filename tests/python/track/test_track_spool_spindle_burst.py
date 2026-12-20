"""Full source configurations through rule 5 and its immediate read pass."""

import itertools
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle as s
from research.track.spool import spindle_burst as b


def source(word, payload, used=None):
    """Individual cyclic-tag pops, with no thinning or substitution shortcut."""
    program = "".join("00010000" if a == "1" else "00100000" for a in payload)
    table = ["001000000000", "000100000000", "10000000", "01000000",
             "001000000000", program+"0000", "", ""]
    phase, tape = 0, s.letters(word)
    yield phase, tape
    for _ in range(2*s.depth(len(word))+2):
        for _ in range(len(tape)):
            head, tape = tape[0], tape[1:]
            if head == "1":
                if used is not None:
                    used.add(phase)
                tape += table[phase]
            phase = (phase+1) % 8
        yield phase, tape


class Burst(unittest.TestCase):
    def test_variable_parts(self):
        for k in range(1, 10):
            codes = tuple((24, 14, s.STOCK[m]) for m in ("drop",)+("vacant",)*k)
            self.assertEqual(b.compile_parts(codes),
                             s.compile_stock(("drop",)+("vacant",)*k))

    def test_literal_inputs(self):
        for payload in ("", "10", "0110100"):
            for size in (1, 5, 6, 8, 21):
                n = s.depth(size)
                zero = b.layout("0"*size, payload).data
                self.assertEqual(len(zero), (b.span(payload, n)+8)*(size+(1 << (n-1))+1))
                for i in range(size):
                    changed = b.layout("0"*i+"1"+"0"*(size-1-i), payload).data
                    self.assertEqual([j for j, (a, c) in enumerate(zip(zero, changed)) if a != c],
                                     [b.origin(payload, n, i)+6, b.origin(payload, n, i)+7])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_all_rules(self):
        used = set()
        cases = ["".join(x) for n in range(1, 6) for x in itertools.product("01", repeat=n)]
        cases.extend(["10110001", "010111001101", "01010011101000", "11001000"*6])
        for w in cases:
            for p in ("", "0", "1", "1010", "0110100"):
                _, rows = b.replay(w, p)
                self.assertEqual(list(b.epochs(s.depth(len(w)), rows)), list(source(w, p, used)))
        self.assertEqual(used, set(range(8)))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_program_and_edits(self):
        for w in ("10101", "011000100", "11000010011100"):
            n = s.depth(len(w))
            for p in ("", "100", "101001011100100"):
                _, normal = b.replay(w, p)
                for i in range(0, len(w), 1 << n):
                    alt = w[:i]+str(int(w[i]) ^ 1)+w[i+1:]
                    _, expected = b.replay(alt, p)
                    _, actual = b.replay(w, p, edit=i)
                    first = 2*n+1
                    self.assertEqual(actual, normal[:first]+expected[first:])
                    self.assertEqual(list(b.epochs(n, actual))[-2:], list(source(alt, p))[-2:])

    def test_reject_bad_edits(self):
        for bad in (-1, 1, 3, 5, 6):
            with self.assertRaises(ValueError):
                b.replay("11111", "101", "python", edit=bad)


if __name__ == "__main__":
    unittest.main()
