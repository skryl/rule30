from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.double_relay_bobbin_track.post_dovetail.double_relay_bobbin_track_post_dovetail import PROGRAM, fixture, fresh, miniature, replay, tile
from research.general.orbits.orbits import EXE


class DovetailTests(TestCase):
    def test_common_marker(self):
        for m in (0, 3, 11):
            a = tile(m, "1011001", "111000")
            self.assertEqual(a.start, -885-m)
            for word in ("", "1010", "0"*74+"1"):
                b = tile(m, "1011001", word)
                self.assertEqual(a.data[:923+m], b.data[:923+m])
                for p in (1, 5, 8, 47):
                    self.assertEqual(fresh(b, p), ("0", "1"))

    def test_two_generated_commands(self):
        for word in ("01", "11"):
            records = miniature(word)
            self.assertEqual([r.raw for r in records],
                             [int(w[0]) for _, w in PROGRAM.states(word, 3)])
            self.assertEqual(records[2].raw, int(word == "11"))
            for u, v in zip(records, records[1:]):
                self.assertLess(u.tick, v.tick)
                self.assertLess(u.site, v.site)
                self.assertGreater(u.tap, v.tap)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_one_cell_initial_difference(self):
        a, b = fixture(0), fixture(1)
        self.assertEqual(a.start, b.start)
        self.assertEqual(a.start+len(a.data)-1, 346)
        self.assertEqual(a.data[:-1], b.data[:-1])
        self.assertNotEqual(a[346], b[346])
        self.assertEqual(a.data[:-1], fixture(0, east="101110").data[:len(a.data)-1])

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_constant_permit(self):
        for bit in (0, 1):
            for flip in (None, 165, 163):
                got = replay(bit, east="01011", flip=flip)
                value = 0 if flip == 163 else bit ^ (flip == 165)
                self.assertEqual(got.launch, f"0110{bit}")
                self.assertEqual(got.receipt, f"0110{value}")
                self.assertEqual(got.matches, (101204, 169348) if value else ())

    def test_rejections(self):
        with self.assertRaises(ValueError):
            tile(0, "1"*923, "")
        with self.assertRaises(ValueError):
            miniature("10")
        with self.assertRaises(ValueError):
            replay(0, flip=164)
