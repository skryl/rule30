from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return import SLOTS
from research.bobbin.logic_return.bobbin_logic_return_tail_spindle import (
    BIAS, CUT, GAIN, UNIT, replay,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import generations


class SpindleTest(TestCase):
    def test_tape(self):
        for k in UNIT:
            s = UNIT[k]*k+UNIT[k][:CUT[k]]
            raw = ''.join(SLOTS[int(d)] for d in s)+'00'
            history = list(generations(raw, 12-k))
            self.assertEqual(replay(k, k), (
                len(raw), history[-1][0], tuple(row.write for _, _, row in history)))

    def test_first(self):
        for k in UNIT:
            for n in range(5):
                self.assertEqual(replay(k, n).cursors[1], (n-k) % 5)

    def test_all_pairs(self):
        for k in UNIT:
            seen = set()
            for a in range(5):
                for b in range(5):
                    n = 5*(5*b+a)+k
                    history = replay(k, n).cursors
                    self.assertEqual(history[-2:], ((3*a+k-3) % 5,
                                     (BIAS[k][a]+GAIN[k]*b) % 5))
                    self.assertEqual(history, replay(k, n+125*10**6).cursors)
                    seen.add(history[-2:])
            self.assertEqual(len(seen), 25)

    def test_invalid(self):
        for k, n in ((0, 1), (4, 1), (2, -1)):
            with self.assertRaises(ValueError):
                replay(k, n)
