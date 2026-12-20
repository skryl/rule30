"""Every two-bit instruction and transfer on the common field schedule."""

from itertools import product
import unittest

from research import REPO_ROOT
from research.track.spool import quotient_chain as chain
from research.track.spool import quotient_window as window


class QuotientChain(unittest.TestCase):
    def test_windows(self):
        for i, branch, n in product(range(window.WIDTH), (False, True), range(4)):
            self.assertEqual(window.run("subtract", i, branch, n),
                             n if branch else (n-1) % 4)
            self.assertEqual(window.run("toffoli", i, branch, n),
                             n ^ (2 if branch and n % 2 else 0))

    def test_gate_and_relay(self):
        for branch in (False, True):
            seq = chain.stream(branch)
            self.assertEqual(len(seq), 2388)
            self.assertEqual({x[:2] for x in seq}, set(product((0, 1), repeat=2)))
            for k, (low, high, result) in enumerate(seq):
                self.assertEqual(result, high ^ (branch and low))
                self.assertEqual(result, seq[(k+1) % len(seq)][0])
            # The bridge's action on any two bits is a constant shift of
            # the high bit. It cannot mix an edited low into the high.
            a, _, c = chain._maps(branch, True)
            self.assertEqual((a, c), (0, 0))

    def test_lean(self):
        for key, module in (("Window", window), ("Chain", chain)):
            path = REPO_ROOT / "Rule30" / f"TrackSpoolQuotientField{key}Check.lean"
            self.assertEqual(path.read_text(), module.lean())


if __name__ == "__main__":
    unittest.main()
