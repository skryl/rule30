"""Literal fixed-program thinnings and causal byte transport."""

import itertools
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle as s


def step(phase, tape):
    """The actual table. Rule 5 is unreachable on every tested pass."""
    table = ["001000000000", "000100000000", "10000000", "01000000",
             "001000000000", None, "", ""]
    for _ in range(len(tape)):
        head, tape = tape[0], tape[1:]
        if head == "1":
            if table[phase] is None:
                raise AssertionError("passed the high-phase boundary")
            tape += table[phase]
        phase = (phase+1) % 8
    return phase, tape


class Spindle(unittest.TestCase):
    def test_stock(self):
        for n in range(1, 9):
            p = s.compile_stock(("keep",)*n)
            self.assertEqual(s.steady(24*n), p)
        for mode in s.STOCK:
            for a in ((None,) if mode == "vacant" else (0, 1)):
                for extra in range(16):
                    data = s.STOCK[mode] | s.MARK[a] << 24 | extra << 32
                    emitted = (s.advance(data, 7) >> 10) & 4095
                    self.assertEqual(emitted, s.RECORD[a])
                    self.assertEqual(s.advance(data, 14) & 255,
                                     s.MARK[a if mode == "keep" else None])

    def test_layout(self):
        for size in range(1, 21):
            n = s.depth(size)
            zero = s.layout("0"*size).data
            self.assertEqual(len(zero), (24*n+8)*(size+1))
            for i in range(size):
                changed = s.layout("0"*i+"1"+"0"*(size-1-i)).data
                self.assertEqual([j for j, (a, b) in enumerate(zip(zero, changed)) if a != b],
                                 [s.origin(n, i)+6, s.origin(n, i)+7])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_epochs(self):
        cases = ["".join(x) for n in range(1, 7) for x in itertools.product("01", repeat=n)]
        cases.extend(["10110001", "010111001101", "10"*16, "11001000"*16])
        for w in cases:
            _, rows = s.replay(w)
            phase, tape = 0, s.letters(w)
            for i, slots in enumerate(rows):
                self.assertEqual(s.decode(slots), (phase, tape))
                if i+1 < len(rows):
                    phase, tape = step(phase, tape)
            self.assertEqual(phase, 4)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_edits(self):
        w = "01011001"
        _, normal = s.replay(w)
        for k in range(s.depth(len(w))):
            for j in range(0, len(w), 1 << k):
                alt = w[:j]+str(int(w[j]) ^ 1)+w[j+1:]
                _, expected = s.replay(alt)
                for y in (False, True):
                    _, actual = s.replay(w, edit=(j, k, y))
                    first = 2*k+1+int(y)
                    self.assertEqual(actual, normal[:first]+expected[first:])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_many_reuses(self):
        for value in (0, 1):
            for edit in (None, (0, False), (17, True), (201, False)):
                _, packets = s.transport(value, 256, edit=edit)
                for k, packet in enumerate(packets):
                    bit = value ^ int(bool(edit and k > 2*edit[0]+int(edit[1])))
                    self.assertEqual(packet, (s.records if k % 2 else s.letters)(str(bit)))


if __name__ == "__main__":
    unittest.main()
