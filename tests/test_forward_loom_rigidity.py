import unittest
from pathlib import Path

from research.forward_loom.rigidity.forward_loom_rigidity import CASES, columns, prior, step, table


class RigidityTest(unittest.TestCase):
    def test_inverse(self):
        for width in range(10):
            mask = (1 << width) - 1
            for x in range(4 << width):
                self.assertEqual(prior(step(x) & mask, width, x >> width), x)

    def test_carriers(self):
        for s, q, k, _ in CASES:
            rows = columns(s, q, k)
            n = len(rows)
            for t in range(k):
                x = sum(((col >> t) & 1) << j for j, col in enumerate(rows))
                y = sum(((col >> ((t + 1) % k)) & 1) << j for j, col in enumerate(rows))
                self.assertEqual(step(x | (x << n)) % (1 << n), y)
                self.assertEqual((x >> ((-1 - 2*t) % n)) & 1, 0)
            self.assertFalse(any(all(((v >> t) ^ (v >> ((t + d) % k))) & 1
                                     for t in range(k)) for v in rows for d in range(k)))

    def test_tables(self):
        root = Path(__file__).resolve().parents[1]
        self.assertEqual((root / "Rule30/ForwardLoomRigidityTable.lean").read_text(), table())
