"""Four common-register starts and five distinguishable arrival buckets."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.grid_revisit import grid_revisit_quart as q
from research.general.orbits.orbits import EXE


class Coordinates(unittest.TestCase):
    def test_register_bits(self):
        for s in range(4):
            pattern = q.home.packet(q.ENTRY[s])
            self.assertEqual(pattern[4] + pattern[7], f"{s:02b}")

    def test_count_and_saturation(self):
        self.assertEqual([q.Job("100").measured(s) for s in range(4)], [1, 2, 3, 4])
        self.assertEqual(q.Job("1" * 1000).measured(0), 4)
        with self.assertRaises(ValueError):
            q.Job("000", 1).measured(0)
        with self.assertRaises(ValueError):
            q.Job("0", 0, (0, 1, 2, 3, 4))


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Register(unittest.TestCase):
    def test_two_independent_cells(self):
        jobs = (q.Job("1"),)
        rows = [q.install(jobs, s, pins=True) for s in range(4)]
        for s, row in enumerate(rows):
            differences = [i + row.start for i, b in enumerate(row.data) if b != rows[0].data[i]]
            self.assertEqual(differences, [i for i, k in ((73, 2), (78, 1)) if s & k])
            self.assertEqual(q.replay(jobs, s, pins=True)[1], ((69693, s), (151503, (s + 1) % 4)))

    def test_every_input_and_every_bucket(self):
        jobs = (q.Job("010", 1), q.Job("001"))
        common = set()
        for i in range(4):
            row = q.install(jobs, i)
            common.add(row.data[: -row.start])
            _, visits = q.replay(jobs, i, right="00111011")
            self.assertEqual([v for _, v in visits], [i, i, (i + 1) % 4])
        self.assertEqual(len(common), 1)

    def test_crossing_and_return(self):
        jobs = (q.Job("110", 1), q.Job("1"), q.Job("1"))
        self.assertEqual(q.replay(jobs, 2)[1],
                         ((0, 2), (85365, 3), (167175, 0), (248985, 1)))

    def test_large_excess_and_positive_floor_from_old_state(self):
        jobs = (q.Job("11111111", 0, (0, 1, 2, 0, 3)), q.Job("", 1))
        self.assertEqual([v for _, v in q.replay(jobs)[1]], [0, 3, 2])


if __name__ == "__main__":
    unittest.main()
