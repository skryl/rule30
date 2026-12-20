"""Verify a single 34-tick timeout and successive generated controls."""

from itertools import product
import unittest

from research import REPO_ROOT
from research.general.orbits.orbits import EXE
from research.hidden_tile.follow.hidden_tile_follow_deadline import Block, comparison, install, replay
from research.hidden_tile.follow.hidden_tile_follow_deadline_proof import lean
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Deadline(unittest.TestCase):
    def test_certificates(self):
        source = REPO_ROOT / "Rule30" / "HiddenFollowDeadlineCheck.lean"
        self.assertEqual(source.read_text(), lean())

    def test_bad_block(self):
        with self.assertRaises(ValueError):
            Block("Q").section()
        with self.assertRaises(ValueError):
            Block("H", "00", "0", "0").section()

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_one(self):
        for d, op in product(range(2), "HN01"):
            r = replay(d, [Block(op)], alarm=False)
            self.assertEqual(r.sampled[0][2], d)
            self.assertEqual(r.result, {"H": d, "N": 1-d, "1": 1, "0": 0}[op])

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_counter_reset(self):
        first = comparison("H,101,000")
        other = comparison("H,101,101")
        last = comparison("N,0,0")
        x, *xs = install(1, [first, last], alarm=False)
        y, *ys = install(1, [other, last], alarm=False)
        self.assertEqual(xs, ys)
        self.assertEqual(x.data[:-first.width-68], y.data[:-other.width-68])
        self.assertNotEqual(x.data, y.data)
        for b, expected in ((first, 1), (other, 0)):
            r = replay(1, [b, last], alarm=False)
            self.assertEqual(r.result, expected)
            self.assertEqual(r.sampled[1][0], 1040+first.cost)
            self.assertEqual(r.sampled[1][2], 1-expected)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_raw_cell_drives_later_blocks(self):
        u = [comparison("H,10,01"), Block("N"), Block("H")]
        normal = replay(1, u, alarm=False)
        changed = replay(1, u, alarm=False, flip=1)
        self.assertEqual(normal.sampled[:2], changed.sampled[:2])
        self.assertEqual([v for _, _, v in normal.sampled], [1, 0, 1])
        self.assertEqual([v for _, _, v in changed.sampled], [1, 0, 0])
        self.assertEqual((normal.result, changed.result), (1, 0))


if __name__ == "__main__":
    unittest.main()
