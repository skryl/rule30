from unittest import TestCase

from research.double_relay_bobbin_track.solo_fence.double_relay_bobbin_track_solo_fence import SITE, control
from research.double_relay_bobbin_track.solo_fence_pair.double_relay_bobbin_track_solo_fence_pair import assemble, generated, replay
from research.general.orbits.orbits import sample


class PairTests(TestCase):
    def test_retuning(self):
        for word, queue, receipt, changes in (
                ("1", "01", 7159, 1811), ("10", "1", 1271, 317)):
            q, before, after, board = generated(word)
            self.assertEqual(q, queue)
            self.assertEqual((before.tap, after.tap), (2, 2))
            self.assertEqual(before.tick - after.tick, 35 * 128)
            self.assertEqual(before.raw, after.raw)
            self.assertEqual(board.flights[0].receipt, receipt)
            clean = replay(board)
            self.assertEqual(clean.column[9], "1")
            self.assertEqual(clean.changes, (changes,))
            self.assertEqual(clean.launches, (int(q[0]),))
            self.assertEqual(clean.hits, (receipt - 1,) if q[0] == "1" else ())
            changed = replay(board, 0)
            self.assertEqual(changed.column[:receipt], clean.column[:receipt])
            self.assertEqual(changed.column[receipt], q[0])
            self.assertEqual(receipt - 1 in changed.hits, q[0] == "0")

    def test_repeated(self):
        for east, bits, hits in (("", (1, 1, 1, 0), (16, 51, 77)),
                                  ("0011", (1, 1, 0, 1), (16, 51, 99)),
                                  ("11100", (1, 1, 0, 0), (16, 51))):
            b = assemble(east, ((10, 4), (23, 6), (10, 8), (12, 5)))
            clean = replay(b, backend="python")
            self.assertEqual((clean.launches, clean.hits), (bits, hits))
            self.assertEqual(replay(b), clean)
            for i, f in enumerate(b.flights):
                edited = replay(b, i)
                self.assertEqual(edited.column[:f.receipt], clean.column[:f.receipt])
                self.assertEqual(f.receipt - 1 in edited.hits, not bits[i])
                self.assertEqual(clean.column[f.receipt + 1], "1")
                self.assertEqual(clean.column[f.tick - f.hops], "1")

    def test_strict(self):
        b = assemble("101110", ((10, 7), (17, 2), (20, 11)))
        for f in b.flights:
            ray = f.site - f.tick
            _, bits = sample(b.row, [(t, ray + t, 2) for t in range(f.tick)], "python")
            pins = tuple(sum(int(w[j]) << t for t, w in enumerate(bits)) for j in range(2))
            self.assertEqual(f.pins, pins)
            actual = "".join(str(b.row[ray - 1 - i]) for i in range(2 * f.hops))
            self.assertEqual(actual, control(f.tick, f.hops, pins)[:-1])

    def test_start(self):
        b = assemble("11", ((1, 2), (1, 2)), "0000")
        self.assertEqual(replay(b).column[4], "1")
        self.assertEqual(b.row[SITE - 3], 0)
        with self.assertRaises(ValueError):
            assemble("1", ())
        with self.assertRaises(ValueError):
            generated("0")
