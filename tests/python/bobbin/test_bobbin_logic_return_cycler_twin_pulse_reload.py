"""Check the independently evolved binary queue at every gate boundary."""

import unittest
from itertools import product

from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_reload import (
    EXITS,
    checkpoints,
    gate,
    literal,
)
from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_scan import replay


class ReloadTest(unittest.TestCase):
    def test_standalone(self):
        for current, left, right in product((0, 3, 5, 8), (1, 6), (0, 4)):
            work = "320414"
            word = gate((left, right), work) + "3" * (4*current)
            start = literal(word, (current + 1) % 5)
            row = list(replay(start, 5))[-1]
            n = left if current % 5 == 0 else right
            self.assertEqual((row.rear, row.labels), ((1+n) % 5, work + "3"*(4*n)))

    def test_terminal_programs(self):
        for phase in range(5):
            exits = ((phase, "43210"), ((phase+1) % 5, "001243"))
            for v in (5, 8):
                last, _ = list(checkpoints([(v, 1)], exits))[-1]
                self.assertEqual((last.rear, last.labels), exits[int(v == 8)])

    def test_reloaded_count_controls_further_work(self):
        for first in (5, 8):
            pairs = [(first, 1), (3, 0)]
            result = list(checkpoints(pairs))
            self.assertEqual([c for _, c in result], [0, first, 3 if first == 5 else 0, None])
            row = result[-1][0]
            self.assertEqual((row.rear, row.labels), EXITS[int(first == 5)])

    def test_bad_promise(self):
        with self.assertRaises(ValueError):
            list(checkpoints([(1, 5)]))


if __name__ == "__main__":
    unittest.main()
