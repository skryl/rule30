"""Programmable wake selectors, including interventions and raw input plates."""

import unittest
from itertools import product

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_phase_fork_wake_table as table
from research.general.grid_revisit.grid_revisit_phase_fork_wake_table_proof import (
    lean, profiles, select_lean,
)
from research.general.orbits.orbits import EXE


class Selector(unittest.TestCase):
    def test_certificates(self):
        root = REPO_ROOT / "Rule30"
        self.assertEqual(lean(), (root / "GridRevisitPhaseForkWakeTableCheck.lean").read_text())
        self.assertEqual(select_lean(), (root / "GridRevisitPhaseForkWakeTableMask.lean").read_text())
        self.assertEqual(len(list(profiles())), 16*4*2*2*2)

    def test_independence(self):
        reference = table.ternary(0, 0, 0, 0)
        self.assertEqual((reference.start, reference.left, len(reference.right)), (-57960, "0", 12226))
        for mask in range(16):
            row = table.ternary(0, 0, 0, mask)
            self.assertEqual(row.data[32:], reference.data[32:])
            self.assertEqual(row.right, reference.right)
        for i in range(3):
            row = table.ternary(int(i == 0), int(i == 1), int(i == 2), 0)
            diff = [j+row.start for j, (a, b) in enumerate(zip(reference.data, row.data, strict=True))
                    if a != b]
            low, high = [(3159, 3159+12226), (-11022, -5511), (-54395, -40975)][i]
            self.assertTrue(diff)
            self.assertGreaterEqual(min(diff), low)
            self.assertLess(max(diff), high)


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class OnOrbit(unittest.TestCase):
    def test_ternary(self):
        for mask, a, b, c in product(range(16), range(2), range(2), range(2)):
            h = (1-a)+2*(1-(a ^ b))
            row = table.ternary(a, b, c, mask)
            _, z = table.observe(row, 54885, 2*h, mask, audit=mask == 3 and h == c == 1)
            self.assertEqual((z.tick, z.site), (55156+68*h, -2804+68*h))
            self.assertEqual((z.data, z.head, z.word), (c, 0x1E92B8C32, table.code(0, c)))
            self.assertEqual(z.inlet, table.selector(mask)[(229+68*h) % 272])
            self.assertEqual(z.result, c & (mask >> h))

    def test_delayed(self):
        row = table.ternary(1, 1, 1, 4, k=2)
        _, z = table.observe(row, 54885, 2160+4, 4)
        self.assertEqual((z.tick, z.result), (55156+68*2+34*2160, 1))

    def test_general_xor_and_intervention(self):
        for requests, data, operands in (("1", "0", "0001"), ("1", "0", "1000"),
                                         ("01", "11", "0000"), ("01", "10", "1000")):
            k = requests.index("1")
            delay, d = 270*k, int(data[k])
            for bit in operands:
                delay += 1-d
                d ^= int(bit)
            for flip in (True, False):
                mask = 1 << ((delay//2) % 4)
                _, v = table.replay(requests, data, operands, mask, flip=flip, audit=flip)
                self.assertEqual(v.wake_time, table.epoch(4)+34*delay)
                self.assertEqual(v.tick, table.epoch(4)+271+68*(delay//2))
                self.assertEqual((v.data, v.head), (d, 0x1E92B8C32))
                self.assertEqual(v.word, table.code(delay % 2, d ^ flip))
                self.assertEqual(v.result, (d ^ flip)*(delay % 2 == 0))


if __name__ == "__main__":
    unittest.main()
