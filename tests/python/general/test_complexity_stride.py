from pathlib import Path
import re
from unittest import TestCase

from research.general.complexity import stride as s


class StrideTest(TestCase):
    def test_table(self):
        path = Path(__file__).resolve().parents[3] / "Rule30" / "ComplexityStrideSixteen.lean"
        words = tuple(int(x, 16) for x in re.findall(r"0x[0-9a-f]+", path.read_text()))
        self.assertEqual(words, s.SMALL.words + s.PLAIN.words)
        for j, word in enumerate(s.PLAIN.words):
            self.assertEqual(s.read(word), j)
        for j, word in enumerate(s.SMALL.words):
            self.assertEqual(word ^ s.SMALL.words[(j+8) % 16], 1 if j % 2 else 2)

    def test_wide(self):
        path = Path(__file__).resolve().parents[3] / "Rule30" / "ComplexityStrideWide.lean"
        self.assertEqual([int(x, 16) for x in re.findall(r"0x[0-9a-f]+", path.read_text())],
                         [s.WIDE.words[0]])
        self.assertEqual(len({w % (1 << 17) for w in s.WIDE.words}), 32)
        self.assertTrue(s.drives(s.SOURCE.origin))
        self.assertEqual(s.coupling(), 0)
        for j, word in enumerate(s.WIDE.words[:16]):
            self.assertEqual(word ^ s.WIDE.words[j+16], 1 if j % 2 else 2)
        _, labels = s.WIDE.replay(27, range(35), east="0001011")
        self.assertEqual(labels, [(27+t) % 32 for t in range(35)])

    def test_eastern_edge(self):
        for x in range(256):
            guarded = s.two_ticks(2*x) >> 4 == s.two_ticks(2*x+1) >> 4
            if guarded:
                self.assertEqual(s.advance(x, 8), s.two_ticks(2*(x | (4 << 8))) >> 4 & 255)
            else:
                with self.assertRaises(ValueError):
                    s.advance(x, 8)

    def test_replay(self):
        for bank in s.SMALL, s.PLAIN:
            for phase in range(16):
                _, labels = bank.replay(phase, range(19), east="10100111")
                self.assertEqual(labels, [(phase+t) % 16 for t in range(19)])
            self.assertEqual(bank.replay(13, [0, 1, 31, 64])[1],
                             bank.replay(13, [0, 1, 31, 64], backend="python")[1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            s.SMALL.replay(0, [-1])
        with self.assertRaises(ValueError):
            list(s.columns(16, 32, s.SMALL.origin ^ (1 << 48)))
        with self.assertRaises(ValueError):
            list(s.columns(16, 31, s.SMALL.origin))
