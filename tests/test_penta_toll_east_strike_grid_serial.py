"""Serial source checks independent of the large physical gate constants."""

import itertools
import unittest

from research.penta_toll_east.strike_grid_serial.penta_toll_east_strike_grid_serial import (
    STEP, advance, frame, initial, letters, mark, mask, parse, ring, stages, sweep,
)
from research.general.rule30.rule30 import Row, words


class Serial(unittest.TestCase):
    def test_window(self):
        for left, w in itertools.product(words(3), words(4)):
            m, n = len(left), len(w)
            if m+n:
                x = Row(left+w, -m)
                last = list(x.cone(0, m+n-1, m))[-1]
                self.assertEqual(sweep(left, w), "".join(map(str, last)))
            else:
                self.assertEqual(sweep(left, w), "")

    def test_spacer(self):
        w = int(letters("10000000")[::-1], 2)
        self.assertEqual(w, 0x5557)
        checks = {30: 0xc7dc, 376: 0x411d, 406: 0x8fb9}
        for t in range(1, 407):
            w = ring(w)
            if t in checks:
                self.assertEqual(w, checks[t])
        self.assertEqual(w, ((checks[30] << 1) & 65535) | (checks[30] >> 15))

    def test_framing(self):
        for w in words(8):
            self.assertEqual(parse(frame(w)), (w, 0, "1"))
            self.assertEqual(frame(w)[5], "1" if w else "0")
            self.assertEqual(mark(w)[6:], w)
            if w:
                data = w[0]+"0"*56+letters(w)+"0"
                self.assertEqual(initial(data), frame(w))
                # The mask is mounted on whole 8-bit Weave letters only.
                if len(w) % 8 == 0:
                    self.assertEqual(initial(data[:1]+mask(frame(w))[8:-1]), mask(frame(w)))
        with self.assertRaises(ValueError):
            parse("1"*64)
        with self.assertRaises(ValueError):
            parse(frame("0")[:7]+"1"+frame("0")[8:])
        with self.assertRaises(ValueError):
            stages(())

    def test_involution(self):
        for n in range(1, 120):
            for pattern in ("0", "1", "01011001", "111010"):
                text = (pattern*120)[:n]
                self.assertEqual(mask(mask(text)), text)
                self.assertEqual(mask(text)[:64], text[:64])
        for letter, phase in (("10000000", "10"), ("01000000", "01")):
            self.assertEqual(mask(frame(letter))[64:], phase*8+"11")
            self.assertEqual(ring(int(phase*8, 2)), int(phase*8, 2))

    def test_programs(self):
        for rules in itertools.product(("", "0", "11", "010"), repeat=2):
            ops = stages(rules)
            for w in words(4):
                expected = w
                for r in rules:
                    expected = expected[1:]+(r if expected.startswith("1") else "")
                text = frame(w)
                coded = mask(text)
                for op in ops:
                    old, q, history = parse(text)
                    text = advance(ops, text, stride=8)
                    coded = advance(ops, coded, stride=8, masked=True)
                    self.assertEqual(coded, mask(text))
                    new, stage, log = parse(text)
                    self.assertEqual(stage, (q+1) % len(ops))
                    self.assertEqual(log[:2], "1"+old[0] if old else "00")
                    self.assertTrue(log.endswith(history))
                    self.assertEqual(len(log)-len(history), 8+2*(len(old)-len(new)))
                    self.assertEqual(ops[q], op)
                self.assertEqual(parse(text)[:2], (expected, 0))
                self.assertEqual(len(text), len(frame(w))+8*len(ops))

    def test_exact_stride(self):
        original = frame("1")
        result = advance(stages(("0",)), original)
        self.assertEqual(len(result), len(original)+STEP)
        self.assertEqual(parse(result)[:2], ("10", 1))
        self.assertEqual(mask(result)[5], "1")
