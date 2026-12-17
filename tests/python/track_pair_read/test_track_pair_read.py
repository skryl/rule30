import unittest
from itertools import product

from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program
from research.track_pair_read.overview.track_pair_read import latch, replay


class PairReadTest(unittest.TestCase):
    def test_latch(self):
        self.assertEqual(latch("1100", "0100"), ("11", 3))
        self.assertEqual(latch("001", "010"), ("10", 1))
        self.assertEqual(latch("000", "110"), ("01", 2))
        for a, b in [("", ""), ("0", "00"), ("000", "000")]:
            with self.assertRaises(ValueError):
                latch(a, b)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for raw photographs")
    def test_generated(self):
        got = replay(Program(("0",)), "1", 3)
        self.assertEqual([r.head for r in got], ["1", "0", None])
        self.assertEqual([r.pair for r in got], ["11", "01", "10"])
        self.assertEqual([r.depth for r in got], [14, 27, 35])
        self.assertEqual([r.launch for r in got], [0, 2112, 3648])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for raw photographs")
    def test_truth(self):
        for p in (Program(("",)), Program(("1",)), Program(("0", ""))):
            for length in range(3):
                for bits in product("01", repeat=length):
                    w = "".join(bits)
                    got = replay(p, w, 2)
                    self.assertEqual([r.head for r in got],
                                     [t[0] if t else None for _, t in p.states(w, 1)])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for raw photographs")
    def test_eight_phases(self):
        for w in ("", "0", "1"):
            self.assertEqual(replay(Program(("",)*8), w, 1)[0].head, w or None)

class TrialTest(unittest.TestCase):
    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for raw photographs")
    def test_no_launch_oracle(self):
        from research.track_pair_read.overview.track_pair_read import encode, search
        for rule, answer in [("0", "10"), ("1", None)]:
            p = Program((rule,))
            self.assertEqual(search(p, encode(p, "1"), 2), answer)
            self.assertEqual(search(p, encode(p, ""), 2), "")
            self.assertEqual(search(p, encode(p, "0"), 2), "0")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for raw photographs")
    def test_wrong_dates(self):
        from research.track_pair_read.overview.track_pair_read import encode, trial, written
        for rule in ("", "0", "1"):
            p = Program((rule,))
            for word in ("", "0", "1", "01", "10", "111"):
                row = encode(p, word)
                for h in ("", "0", "1", "00", "01", "10", "11"):
                    with self.subTest(rule=rule, word=word, h=h):
                        self.assertEqual(trial(p, row, h), h == word + written(p, h))

    def test_schedule(self):
        from research.track_pair_read.overview.track_pair_read import plan, written
        p = Program(("10", "", "0"))
        self.assertIsNone(plan(p, "1"))
        self.assertEqual(written(p, "10111"), "10010")
        with self.assertRaises(ValueError):
            plan(p, "2")
