import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.beacon.tag_relay_apex_beacon import LONG, SHORT, detect, replay, word
from research.tag_relay_apex.beat.tag_relay_apex_beat import MARK, baseline, starts
from research.tag_relay_apex.selvedge.tag_relay_apex_selvedge import quiet


class BeaconTests(unittest.TestCase):
    def test_windows(self):
        for wide, probes, size, distance in ((False, SHORT, 3286, 3263), (True, LONG, 5242, 5218)):
            w = word(wide)
            self.assertEqual(len(w), size)
            self.assertEqual(w[:7], MARK)
            self.assertTrue(all(w[i] == "1" for i in probes))
            self.assertEqual(detect(w, wide=wide), (0,))
            for d in range(1, distance+1):
                self.assertTrue(any(22 <= j-d <= 422 for j in probes))
            self.assertEqual(detect(w[:-1], wide=wide), ())
            for j in probes:
                self.assertEqual(detect(w[:j]+"0"+w[j+1:], wide=wide), ())
        for fn in (baseline, quiet):
            self.assertTrue(all(fn(t) == 0 for t in range(22, 423)))
            self.assertEqual(starts("".join(str(fn(t)) for t in range(900))), ())

    def test_unconstrained_suffix(self):
        # Fill the entire uncertified portion of each return with a copy
        # of the alarm word, both at its earliest and latest possible start.
        for wide, k in ((False, 15), (True, 100)):
            d = 2912+23*k
            startup = "".join(str(quiet(t)) for t in range(len(word(wide))))
            for j in (0, 5, d-7):
                fragment = "0"*j+word(wide)[:d-j]+startup
                self.assertIn(j, starts(fragment))
                self.assertEqual(detect(fragment, wide=wide), ())

    def test_domain(self):
        for i, ks in ((-1, ()), (16, ()), (1, (-1,)), (1, (101,))):
            with self.assertRaises(ValueError):
                replay(i, ks)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_ordinary_and_final(self):
        marked = replay(5, (10, 0, 0))
        silent = replay(0, (10, 0, 0))
        self.assertEqual(marked.phases, (5, 5, 11, 5))
        self.assertEqual(marked.hits, (2109, 19661, 53045))
        self.assertEqual(silent.hits, ())
        self.assertGreater(len(silent.raw_hits), 0)
        diff = tuple(i for i, (x, y) in enumerate(zip(marked.column, silent.column)) if x != y)
        self.assertEqual(diff, tuple(t+6 for t in marked.hits))
        self.assertEqual(replay(5, (100,)).hits, (2109,))
        self.assertEqual(replay(5, ()).hits, (2109,))
