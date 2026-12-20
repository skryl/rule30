"""Independent causal effects of the two returning physical cells."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.grid_revisit import grid_revisit_cell as cell
from research.general.orbits.orbits import EXE


class Block(unittest.TestCase):
    def test_raw_bits(self):
        for s in range(4):
            self.assertEqual(cell.raw(s), f"110000{s:02b}1")

    def test_both_control_values(self):
        zero, one = cell.exchange(2)
        for s in range(4):
            r = zero.table[zero.measured(s)]
            self.assertEqual(one.table[one.measured(r)], (s - 1) % 4)

    def test_diagnostics(self):
        with self.assertRaises(ValueError):
            cell.replay(cell.exchange(2), changes=[(2, 6)])
        with self.assertRaises(ValueError):
            cell.replay(cell.exchange(2), changes=[(0, 5)])


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Return(unittest.TestCase):
    def test_perturb_generated_bits(self):
        jobs = cell.exchange(2)

        def check(changes):
            _, visits = cell.replay(jobs, 1, right="010110111", changes=changes)
            self.assertEqual(visits[:2], ((0, 1), (83397, 3)))
            self.assertEqual(visits[2][0], 166794)
            return visits[2][1]

        self.assertEqual(check(()), 0)
        self.assertEqual(check([(1, 6)]), 1)
        self.assertEqual(check([(1, 7)]), 2)
        self.assertEqual(check([(1, 6), (1, 7)]), 3)

    def test_common_supply_and_large_count(self):
        jobs = (cell.Job("110", 1), cell.Job("11110000", 0, (0, 2, 1, 3, 2)))
        rows = [cell.install(jobs, s) for s in range(4)]
        self.assertEqual(len({row.data[:-9] for row in rows}), 1)
        _, visits = cell.replay(jobs, 2)
        self.assertEqual([s for _, s in visits], [2, 3, 2])


if __name__ == "__main__":
    unittest.main()
