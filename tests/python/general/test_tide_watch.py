import unittest
from itertools import product

from research.general.tide_watch.tide_watch import LOCK, TONE, alarm, board, driven, replay, states, tap, trace


class TideWatch(unittest.TestCase):
    def test_literal_source(self):
        self.assertEqual([i for i in range(-192, 128) if board(0)[i] != board(1)[i]], [34])
        self.assertEqual([tap(k) for k in range(6)],
                         [(0, 34), (9, 42), (27, 58), (63, 93), (135, 159), (279, 302)])
        results = list(replay())
        self.assertEqual(len(results), 16)
        self.assertEqual(sum(t is None for *_, t in results), 1)
        self.assertEqual({t for *_, t in results}, {68, 134, 310, 420, None})

    def test_closed_cycle(self):
        bands = states()
        self.assertEqual(sum(map(len, bands)), 1569)
        for r, band in enumerate(bands):
            self.assertEqual(len({v % 2**27 for v in band}), 1)
            for v in band:
                for b in (0, 1):
                    nxt = driven(v | (b << 36), r) % 2**36
                    self.assertIn(nxt, bands[(r+1) % 22])
        self.assertIsNone(alarm(TONE*3))

    def test_later_changes(self):
        for picks in product((False, True), repeat=3):
            edits = [tap(k) for k, b in enumerate(picks, 4) if b]
            edits.extend((t, 42) for t in range(LOCK+1, 911))
            _, observed = trace(board(1), 1000, flips=edits)
            self.assertEqual(observed, (TONE*46)[:1001])


if __name__ == "__main__":
    unittest.main()
