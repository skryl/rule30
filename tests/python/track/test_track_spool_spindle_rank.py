"""Two full physical commands and a static one-hot template."""

import itertools
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle as s
from research.track.spool import spindle_burst as b
from research.track.spool import spindle_reel as r
from research.track.spool import spindle_rank as k


def source(word, payload, count):
    program = "".join("00010000" if a == "1" else "00100000" for a in payload)
    table = ["001000000000", "000100000000", "10000000", "01000000",
             "001000000000", program+"0000", "", ""]
    phase, tape = 0, s.letters(word)
    yield phase, tape
    for _ in range(count):
        for _ in range(len(tape)):
            head, tape = tape[0], tape[1:]
            if head == "1":
                tape += table[phase]
            phase = (phase+1) % 8
        yield phase, tape


def serial(program):
    """Original cell-by-cell stock recurrence as an independent reference."""
    result = []
    for width, ticks, state in reversed(program):
        mask = (1 << (2*ticks))-1
        block = [(state >> r) & 1 for r in reversed(range(width))]
        for target in result:
            bit = target ^ (s.advance(2*state, ticks) & 1)
            block.append(bit)
            state = (2*state+bit) & mask
        result = block
    return "".join(map(str, reversed(result)))


class Rank(unittest.TestCase):
    def test_packed_time(self):
        for n in range(1, 5):
            for i in (0, 1, 1 << n, 2 << n):
                program = tuple(b.parts("10010", n, i))
                self.assertEqual(b.compile_parts(program), serial(program))

    def test_constant_stock(self):
        forms = []
        for marks in ((0, 0), (1, 0), (2, 3)):
            word = k.input_word([2, 3], marks)
            row, extra = r.layout(word, "1010", k.plan([2, 3]))
            stride = b.span("1010", 1)+39*extra+8
            forms.append([row.data[j:j+stride-8] for j in range(0, len(row.data), stride)])
        self.assertEqual(forms[0], forms[1])
        self.assertEqual(forms[1], forms[2])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_two_commands(self):
        for payload, widths in (("1010", [1]), ("0010", [0, 1, 0]),
                                ("0111", [2, 3]), ("01100101", [1, 1])):
            for marks in itertools.product(*(range(w+1) for w in widths)):
                for first in (1, 2):
                    word = k.input_word(widths, marks, first, str(first % 2))
                    n, t = k.check(payload, widths, word)
                    _, rows = k.replay(word, payload, widths)
                    expected = list(source(word, payload, 2*n+2*t+4))
                    self.assertEqual(list(k.epochs(payload, n, t, rows)), expected)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_causal_rank(self):
        # Swap the single high in a width-one frame by editing two distinct
        # generated Z sites. The second half uses the alternate rank at every stage.
        payload, widths = "1010", [1]
        word = k.input_word(widths, [0])
        alternate = k.input_word(widths, [1])
        _, normal = k.replay(word, payload, widths)
        _, expected = k.replay(alternate, payload, widths)
        row, size = r.layout(word, payload, k.plan(widths))
        edits = [r.intervention(payload, 1, len(word), size, i, 2) for i in (2, 6)]
        _, raw = r.sample(row, r.windows(payload, 1, len(word), size), flips=edits)
        actual = [raw[j:j+len(word)+1] for j in range(0, len(raw), len(word)+1)]
        changed = 3+2*(2+2)
        self.assertEqual(actual, normal[:changed]+expected[changed:])
        initial = list(k.epochs(payload, 1, 1, normal))
        altered = list(k.epochs(payload, 1, 1, actual))
        self.assertNotEqual(initial[-1], altered[-1])
        self.assertEqual(altered[5:], list(source(alternate, payload, 8))[5:])

    def test_alignment(self):
        for payload, widths, word in (("01", [1], "001000000"),
                                      ("1010", [1], "000000000"),
                                      ("1010", [1], "001000100"),
                                      ("", [3], "0")):
            with self.assertRaises(ValueError):
                k.check(payload, widths, word)


if __name__ == "__main__":
    unittest.main()
