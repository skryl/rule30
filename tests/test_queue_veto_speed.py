from pathlib import Path
from unittest import TestCase

from research.queue_veto.speed.queue_veto_speed import arrivals, table


class QueueVetoSpeed(TestCase):
    def test_table_generation(self):
        path = Path(__file__).resolve().parents[1] / "Rule30" / "QueueVetoDelay.lean"
        self.assertIn(table(), path.read_text())

    def test_first_transfers(self):
        cases = [(0, 0x1d, 127), (3, 0x43, 137), (5, 7, 135),
                 (10, 1, 130), (10, 0x3f, 143), (11, 0x1d, 129)]
        for backend in ("python", "auto"):
            for phase, seed, initial in cases:
                _, first = arrivals(seed, phase, backend=backend)
                self.assertEqual(first, [0]+[initial+129*n for n in range(4)])

    def test_aligned(self):
        self.assertEqual(arrivals()[1], [0, 129, 258, 387, 516])
