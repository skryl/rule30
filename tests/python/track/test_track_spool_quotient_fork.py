"""Independent plate cell and the physically rerouted next decision."""

from itertools import product
import unittest

from research import REPO_ROOT
from research.track.spool import quotient_fork as fork


class QuotientFork(unittest.TestCase):
    def test_four_outputs(self):
        states = set()
        for q, b in product(range(2), repeat=2):
            r, _ = fork.route(q, b)
            self.assertEqual(r, 2*q+1-b)
            states.add(r)
        self.assertEqual(states, set(range(4)))

    def test_all_tables(self):
        for table, q, b, flip in product(range(16), range(2), range(2), range(2)):
            actual, next_state = fork.visit(table, q, b, flip)
            expected = (table >> (2*q+b)) & 1
            self.assertEqual((actual, next_state), (expected, expected ^ flip))

    def test_causal_skip(self):
        # A control zero skips the following independent datum. A control
        # one passes it. Flip only the first output, leaving the datum set.
        for b in (False, True):
            _, ordinary = fork.visit(6, 0, 0)
            _, altered = fork.visit(6, 0, 0, True)
            self.assertEqual(fork.visit(8, ordinary, b)[0], 0)
            self.assertEqual(fork.visit(8, altered, b)[0], int(b))

    def test_lean(self):
        path = REPO_ROOT / "Rule30/TrackSpoolQuotientFieldForkCheck.lean"
        self.assertEqual(path.read_text(), fork.lean())


if __name__ == "__main__":
    unittest.main()
