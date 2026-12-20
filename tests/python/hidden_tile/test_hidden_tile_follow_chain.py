"""Check the recurrence certificate and physical read-after-write traces."""

from itertools import product
from pathlib import Path
import unittest

from research import REPO_ROOT
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.follow.hidden_tile_follow_certificate import certificate, lean
from research.hidden_tile.follow.hidden_tile_follow_chain import trace
from research.hidden_tile.follow.hidden_tile_follow_computed import install
from research.hidden_tile.index.hidden_tile_index import install as index_row


class FollowChain(unittest.TestCase):
    def test_certificate(self):
        self.assertEqual(lean(), Path(REPO_ROOT, "Rule30/HiddenFollowTables.lean").read_text())
        layers = list(certificate())
        self.assertEqual([len(c) for _, c, _ in layers], [49, 152, 211, 277, 154, 37, 11])
        self.assertEqual(sum(len(t) for _, _, t in layers), 3584)
        self.assertLess(max(layers[-1][1]), 256)

    def test_persistent(self):
        # Both the resting field and the activated tape have gates.
        for data in ("0", "1"):
            row = index_row(data, 0)
            _, events = trace(row, 31, 2, 12, 181, backend="python")
            self.assertEqual(len(events), 12)
            self.assertTrue(all(a.new == b.address for a, b in zip(events, events[1:])))
            self.assertEqual(events, trace(row, 31, 2, 12, 181)[1])

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_continued_reads(self):
        for x, y, b, c in product((0, 1), repeat=4):
            row = install(1, x, y, b, c)
            _, events = trace(row, 1768, 91, 100, 1000)
            self.assertEqual(len(events), 100)
            self.assertEqual(events[0].address, c if x & y else b)
            for prev, cur in zip(events, events[1:]):
                self.assertEqual((prev.done, prev.ray-1, prev.new), (cur.stored, cur.ray, cur.address))
                self.assertTrue(cur.read > cur.stored)
                self.assertEqual(cur.new, cur.old ^ cur.entries[cur.address])

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_interventions(self):
        row = install(1, 1, 1, 0, 1)
        _, events = trace(row, 1768, 91, 30, 500)
        self.assertEqual(len(events), 30)
        for e in events:
            j, r, d = e.ray, e.read, e.done
            window = [(r, j+r-1, 19), (d, j+d-1, 1)]
            _, (actual, _) = sample(row, window)
            _, (other, out) = sample(row, window, flip=(e.stored, j+e.stored))
            self.assertEqual(actual[2:], other[2:])
            self.assertNotEqual(actual[1], other[1])
            # Earlier perturbation can change the old target too.
            self.assertNotEqual(e.new ^ e.old, int(out) ^ int(other[0]))
            # Independently changing a raw entry at the read changes
            # the output iff that entry is selected.
            for i, offset in enumerate((e.gate.u, e.gate.v)):
                _, (_, out) = sample(row, window, flip=(r, j+r+1+offset))
                self.assertEqual(int(out) != e.new, i == e.address)


if __name__ == "__main__":
    unittest.main()
