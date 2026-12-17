import itertools
import unittest

from research.double_relay_bobbin_track.spare import double_relay_bobbin_track_spare as spare
from research.general.orbits.orbits import sample


class SpareTests(unittest.TestCase):
    def test_literal_positions(self):
        d, _, _ = spare.plate(11, 1)
        zero = spare.device(11, 0, 0, 0, 0, n=1)
        for pins in itertools.product((0, 1), repeat=4):
            x = spare.device(11, *pins, n=1)
            expected = [i for i, b in zip((d.entry+2, d.mark, d.mark+1, d.mark+2), pins) if b]
            self.assertEqual([i for i, (a, b) in enumerate(zip(zero.data, x.data)) if a != b], expected)

    def test_the_whole_precontact_pair(self):
        for m in (0, 8, 20):
            d, _, _ = spare.plate(m)
            windows = [(2*i, d.entry-100, d.mark-d.entry+210) for i in range(m+2)]
            for u in (0, 1):
                x, y = [spare.device(m, b, u, 0, 1, "101011", "110") for b in (0, 1)]
                a, c = [sample(z, windows, "python")[1] for z in (x, y)]
                for i, (r, s) in enumerate(zip(a, c)):
                    self.assertEqual([j for j, (p, q) in enumerate(zip(r, s)) if p != q], [102+2*i])

    @unittest.skipUnless(spare.EXE.is_file(), "make orbit_fast")
    def test_all_sixteen_assignments(self):
        for m in (0, 6):
            for b, u, v, w in itertools.product((0, 1), repeat=4):
                r = spare.replay(m, b, u, v, w, "1001011", "011")
                self.assertEqual(r.first is not None, bool(u if b else not u and (v or w)))
                self.assertEqual(r.meeting[2], str(b ^ u))
                if u and not v:
                    self.assertEqual(r.delivery[:2], str(1-b)+"0")

    @unittest.skipUnless(spare.EXE.is_file(), "make orbit_fast")
    def test_two_independent_writes(self):
        high, low, again = (spare.replay(20, 0, 0, 1, 0, edits=ps)
                            for ps in ((), ((4, 0),), ((4, 0), (17, 1))))
        self.assertEqual((high.first, low.first, again.first), (13422, None, 13422))
        self.assertEqual(again.changes, ((8, 3964), (34, 4006)))
        self.assertEqual(again.trip, "111")

    @unittest.skipUnless(spare.EXE.is_file(), "make orbit_fast")
    def test_last_possible_single_edit(self):
        for u in (0, 1):
            for v in (0, 1):
                r = spare.replay(10, u, u, v, 1, edits=[(11, 0)], backend="scalar")
                self.assertEqual(r.changes, ((22, r.layout.port),))
                self.assertIsNone(r.first)

    @unittest.skipUnless(spare.EXE.is_file(), "make orbit_fast")
    def test_dense_updates(self):
        for m in (0, 9, 20):
            edits = [(i, 0) for i in range(m+1)]+[(i, 1) for i in range(0, m+1, 2)]
            report = spare.replay(m, 0, 1, 1, 1, "011101", "101", edits=edits, n=1)
            self.assertEqual(report.first is not None, bool(len(edits) % 2))

    def test_errors(self):
        for ps in [[(2, 1)], [(3, 0)], [(-1, 0)], [(1, 2)]]:
            with self.assertRaises(ValueError):
                spare.replay(1, 0, 1, 1, 0, edits=ps)
        with self.assertRaises(ValueError):
            spare.device(3, 0, 1, 2, 1)
        with self.assertRaises(ValueError):
            spare.replay(5, 0, 1, 0, 0, edits=[(2, 1)])


if __name__ == "__main__":
    unittest.main()
