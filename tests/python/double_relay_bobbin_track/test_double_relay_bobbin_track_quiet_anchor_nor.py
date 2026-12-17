import itertools
import unittest

from research.double_relay_bobbin_track.quiet_anchor_nor.double_relay_bobbin_track_quiet_anchor_nor import (
    TWO, board, depth, evaluate, level, prestored, replay
)


class NorTest(unittest.TestCase):
    def test_disjoint(self):
        for m in range(25):
            self.assertEqual(depth(level(m)), 4**(m+2))
        word = (0, 0, 0, 1)
        base = board(5, word, 0, 0, 0xFADE)
        for a, b in TWO:
            row = board(5, word, a, b, 0xFADE)
            self.assertEqual((base.start, len(base.data)), (row.start, len(row.data)))
            self.assertEqual({base.start+i for i, v in enumerate(row.data) if v != base.data[i]},
                             {p for p, v in zip((5085, 5092), (a, b)) if v})

    def test_words(self):
        for word in ((), *itertools.product((0, 1), repeat=4), (0, 1)*10):
            for a, b in TWO:
                trace = replay(5, word, a, b, z=0xFADE)
                self.assertEqual(trace.final, evaluate(word, (1-a) & b))
                self.assertEqual(trace.alarm, trace.due if trace.final else None)
                if len(word) == 4:
                    self.assertEqual(trace.launch, (36, 5058))
                    self.assertEqual(trace.due, 12691)

    def test_single_gate_edits(self):
        for word in ((0, 0, 0, 0), (1, 0, 1, 1, 0, 0)):
            for i, bit in enumerate(word):
                for r, s in TWO:
                    trace = replay(5, word, 0, 1, edit=(i, r, s))
                    carry = evaluate(word[:i], 1)
                    expected = evaluate(word[i+1:], 1-((bit ^ r) | (carry ^ s)))
                    self.assertEqual(trace.final, expected)
                    self.assertEqual(trace.visits[i][2:], (bit ^ r, carry ^ s))

    def test_three_initial_inputs(self):
        for a, b, c in itertools.product((0, 1), repeat=3):
            pins, place, raw = prestored(1, (0,), a, b, c, z=0x1234)
            self.assertEqual(pins, (5327, 5334, 5207))
            self.assertEqual(place, (64, 5272))
            self.assertEqual(int(raw[-1]), c | ((1-a) & b))
            pins, place, raw = prestored(3, (0, 0, 0), a, b, c, z=0xC0DE)
            self.assertEqual(place[0], 1024)
            self.assertEqual(int(raw[-1]), c | ((1-a) & b))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            level(-1)
        with self.assertRaises(ValueError):
            replay(1, (0, 1), 1, 0, edit=(2, 1, 0))
        with self.assertRaises(ValueError):
            board(1, (0, 2), 0, 1)
        with self.assertRaises(ValueError):
            prestored(0, (0,), 0, 1, 0)


if __name__ == "__main__":
    unittest.main()
