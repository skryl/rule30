"""Four physical states, individual child edits and a period-101 station."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.willow.hidden_tile_willow import BOTH, Job, center, date, install, replay, wait_for
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class Parameters(unittest.TestCase):
    def test_errors(self):
        with self.assertRaises(ValueError):
            wait_for("001")
        with self.assertRaises(ValueError):
            Job((0, 1, 2, 3), (0, 3, 4, 1, 2), 1)
        with self.assertRaises(ValueError):
            replay((), veto=0)
        with self.assertRaises(ValueError):
            install((), test=(0, 0, 0))
        with self.assertRaises(ValueError):
            install((), state=4)

    def test_bound(self):
        for n in range(1000):
            self.assertLessEqual(center(n)+8, 101239+3104*n)
        self.assertEqual((center(3)+8, date(3)), (110159, 703162))


@unittest.skipUnless(all(a.is_file() for a in (EXE, PIN, PRELOAD, INVERSE_EXE)),
                     "needs hidden_tile_pin, preload_fast, inverse_fast and orbit_fast")
class Board(unittest.TestCase):
    def test_slots(self):
        rows = [install(wait_for("01"), i) for i in range(4)]
        self.assertEqual(len({r.data[:-8] for r in rows}), 1)
        self.assertEqual([r.data[-4]+r.data[-1] for r in rows], ["00", "01", "10", "11"])

    def test_all(self):
        for i in range(4):
            jobs = wait_for(f"{i:02b}", 1)
            r = replay(jobs, 3-i, through=15000)
            self.assertEqual((r.states[-2:], r.terminal), ((i, i), BOTH[i]))
        r = replay(wait_for("01", 1), 2, veto=0, through=15000)
        self.assertEqual((r.writers, r.accepted, r.terminal), ("011", "111", 1))

    def test_both(self):
        jobs = wait_for("11", 1)
        r = replay(jobs)
        self.assertEqual((r.states, r.terminal), ((0, 1, 3, 3), 1))
        self.assertEqual((r.first_word, r.first_break, r.ticks), (703122, 703144, 703163))
        for k, states in enumerate(((0, 0, 1, 1), (0, 1, 2, 2), (0, 1, 3, 1))):
            r = replay(jobs, veto=k)
            self.assertEqual(r.flips, ((234+416*k, 110032-192*k),))
            self.assertEqual((r.states, r.terminal), (states, 0))
            self.assertEqual((r.first_word, r.first_break, r.ticks), (None, None, 703163))


if __name__ == "__main__":
    unittest.main()
