"""Direct checks of the 23-tick gate chain."""

import unittest

from research.general.grid_revisit import grid_revisit as gr
from research.general.grid_revisit import grid_revisit_loop as loop


class RevisitLoop(unittest.TestCase):
    def test_both_directions(self):
        trial = loop.certificate()
        self.assertEqual(loop.verify(trial), 110)
        self.assertEqual(trial.dates(), list(range(148, 1414, 23)))

    def test_reconstruct_prefix(self):
        first = loop.reconstruct(gr.DEMO[:3])
        self.assertTrue(loop.certificate().suffix.startswith(first.suffix))
        self.assertEqual(loop.verify(first), 4)

    def test_unlinked(self):
        with self.assertRaisesRegex(AssertionError, "failed link"):
            loop.verify(gr.build(gr.DEMO[:6]))


if __name__ == "__main__":
    unittest.main()
