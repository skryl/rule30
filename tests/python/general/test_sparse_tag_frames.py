from unittest import TestCase, skipUnless

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words
from research.general.sparse_tag.sparse_tag import deadline, source
from research.general.sparse_tag_frames.sparse_tag_frames import age, archive, capacity, edge, inverse, observe, packed, replay, stage


class SparseFramesTest(TestCase):
    def test_gap(self):
        for n in range(120):
            for count in (0, 1, 7, 9, 17, 32, 33, 2048, 8193):
                k = capacity(n, count)
                self.assertGreaterEqual(k, count)
                self.assertLessEqual(age(n, deadline(n)), 512*k)
                for d in (0, 1, 729, 730, 750, 1000):
                    t = age(n, d)
                    self.assertTrue(t <= 512*k or t >= 16320*k)
                    self.assertGreater(age(n, d+1), t)

    def test_slot_frame(self):
        for w in words(8):
            for d, (_, phase, tape) in enumerate(source(w).rounds):
                f = stage(w, d)
                self.assertEqual((f.phase, f.tape), (phase, tape))
                self.assertEqual(f.render(f.width).replace(".", ""), tape)
        self.assertEqual(stage("", 3).width, 343)
        self.assertEqual(stage("01", 1).render(), ".......0100000")

    def test_archive(self):
        for w in ("", "0", "01", "0100", "10110", "1101010111000"):
            right = edge(w)
            data = archive(w)
            self.assertEqual(inverse(data, right), "1"+"".join("1"+b for b in w)+"0")
            self.assertTrue(data.startswith("1"))
            self.assertEqual(len(data), 2*len(w)+2)

    def test_short_window(self):
        self.assertIsNone(observe("0"*100, 100))
        self.assertIsNone(observe("01", 30000))

    @skipUnless(PIN.is_file() and EXE.is_file(), "build orbit_fast and hidden_tile_pin for replay")
    def test_real_rows(self):
        for w, d, tick in (("01", 1, 120768), ("0000", 2, None)):
            _, actual, first = replay(w, d)
            self.assertEqual(actual, stage(w, d))
            self.assertEqual(first, tick)
            self.assertEqual(len(packed(w)), 16)
