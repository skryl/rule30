"""Compare raw two-bit storage before and after a generated decrement."""

import unittest
from itertools import product

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract as gate
from research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_proof import lean
from research.general.orbits.orbits import EXE


class Plate(unittest.TestCase):
    def test_check(self):
        path = REPO_ROOT / "Rule30" / "GridRevisitPhaseForkWakeSubtractCheck.lean"
        self.assertEqual(lean(), path.read_text())

    def test_common_board(self):
        row = gate.install(0, 0, 0, 0)
        for k, a, b, c in product((0, 5), (0, 1), (0, 1), (0, 1)):
            x = gate.install(k, a, b, c)
            self.assertEqual((x.left, x.start, x.right), ("0", gate.RAY, row.right))
            self.assertEqual(x.data[:3577], row.data[:3577])
            self.assertEqual((x[8764+12226*4*k], x[-9055], x[-48781]), (1-a, b, c))


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class OnOrbit(unittest.TestCase):
    def test_decrement(self):
        for k, a, b, c in product(range(4), (0, 1), (0, 1), (0, 1)):
            _, v = gate.replay(k, a, b, c)
            expect = c & (1-a) & (1-b)
            q = k % 2
            z = k//2 ^ (b & (1-(a & q)))
            self.assertEqual((v.wake, v.early_units, v.before), (c, q, 2*z+q))
            self.assertEqual(v.window[3:], f"{expect}01")
            if expect:
                self.assertEqual(v.window[1], "0")
            self.assertEqual((v.after, v.complemented), ((v.before-expect) % 4, 1-v.next_units))

    def test_controlled_borrow(self):
        for k in (0, 2, 4):
            for pin in (None, 0, 2, 3):
                _, v = gate.replay(k, 0, 0, 1, flip=pin)
                self.assertEqual(v.before, k % 4)
                q = k % 4 ^ {None: 0, 0: 2, 2: 1, 3: 0}[pin]
                self.assertEqual(v.after, (q-(pin != 3)) % 4)


if __name__ == "__main__":
    unittest.main()
