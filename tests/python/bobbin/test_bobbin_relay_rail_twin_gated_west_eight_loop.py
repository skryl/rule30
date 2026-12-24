"""Cyclic control on a finite patch between periodic tails."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_west_eight_loop as loop


class WestLoopTests(unittest.TestCase):
    def test_validation(self):
        for bad in ((), (-1,), (10,)):
            with self.assertRaises(ValueError):
                loop.compile_cycle(bad)
        with self.assertRaises(OverflowError):
            loop.compile_cycle((4, 7), limit=5)
        with self.assertRaises(ValueError):
            loop.replay((4,), -1, 1)
        with self.assertRaises(ValueError):
            loop.replay((4,), 0, -1)

    def test_single_phase(self):
        for op in range(10):
            _, (p,), words = loop.replay((op,), 0, 11, "python")
            self.assertEqual(len(p.period), 65 if op == 4 else 67)
            self.assertEqual(len(p.lead), {4: 3, 6: 17}.get(op, 0))
            self.assertEqual(words[-1].bit_length(), 99)
            self.assertEqual(loop.decode(words[-1], 11), ((op,)*11, 0))

    def test_alternating(self):
        for word in (0, 37, 1 << 67):
            _, phases, words = loop.replay((0, 1), word, 12, "python")
            self.assertEqual([v & 1 for v in words[1:]], [0, 1]*6)
            self.assertEqual(len(phases[0].period), 2866)
            self.assertEqual(loop.decode(words[-1], 12), ((0, 1)*6, word))

    def test_two_nonlinear_gates(self):
        for word, expected in ((0, "1000100010001000"), (37, "1010101010100000")):
            _, (a, b), words = loop.replay((6, 8), word, 16, "python")
            self.assertEqual("".join(str(v & 1) for v in words[1:]), expected)
            self.assertEqual(len(a.lead), 421)
            self.assertEqual(len(b.period), 2866)
            self.assertEqual(a.bits(80), a.bits(5000)[:80])
            self.assertEqual(loop.decode(words[-1], 16), ((6, 8)*8, word))

    def test_finite_cones(self):
        p, q = loop.compile_cycle((6, 8))
        for first, second in ((p, q), (q, p)):
            for word in (0, 37, 0xFF):
                # Explicit cell-by-cell evolution instead of the packed update.
                final = list(first.launch(word).cone(-129, -2, 8))[-1]
                self.assertEqual("".join(map(str, reversed(final))), second.bits(128))
