"""Exact tape cycles and legal edits at a fixed three-cell slot."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.reel_station_rewrite.double_relay_reel_station_rewrite import (
    CANONICAL, OTHER, PRIMARY, SHORT, changes, clock, decode, other, replay,
)
from research.general.orbits.orbits import EXE


class Code(unittest.TestCase):
    def test_sources(self):
        tapes = [w for _, w in PRIMARY.states("1", 6)]
        self.assertEqual(tapes, ["1", "001", "01", "1", "001", "01", "1"])
        self.assertEqual([decode(CANONICAL[w]) for w in tapes], tapes)
        self.assertEqual([other(CANONICAL[w]) for w in tapes], list(OTHER.states("01", 6, 2)))

    def test_single(self):
        for src, bits in CANONICAL.items():
            for dst in CANONICAL:
                if src == dst:
                    continue
                f = changes(bits, dst, True)
                self.assertEqual(len(f), 3 if (src, dst) == ("1", "001") else 1)
                self.assertEqual(decode(SHORT.get((src, dst), CANONICAL[dst])), dst)

    def test_invalid(self):
        self.assertRaises(ValueError, decode, "000")
        self.assertRaises(ValueError, other, "101")
        self.assertRaises(ValueError, replay, "11")
        self.assertRaises(ValueError, replay, "1", 0)
        self.assertRaises(ValueError, replay, "1", 3, edit=(3, "01"))


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(),
                     "build orbit_fast and preload_fast to replay the cone")
class Physical(unittest.TestCase):
    def test_unedited(self):
        r = replay("1", 7, right="011101")
        self.assertEqual(r.words, ("1", "001", "01", "1", "001", "01", "1"))
        self.assertEqual(r.starts, (910, 37594, 74278))
        self.assertEqual(r.flips, ())

    def test_all_replacements(self):
        for start in CANONICAL:
            normal = replay(start, 4, right="010011")
            src = normal.words[1]
            for dst in CANONICAL:
                for short in ((True, False) if (src, dst) in SHORT else (True,)):
                    with self.subTest(src=src, dst=dst, short=short):
                        r = replay(start, 4, edit=(1, dst), short=short, right="010011")
                        self.assertEqual(r.before[:2], normal.before[:2])
                        self.assertEqual(r.column[:clock(1)], normal.column[:clock(1)])
                        self.assertEqual(r.words[1], dst)
                        for j in range(1, 4):
                            self.assertEqual(r.words[j] == normal.words[j], dst == src)


if __name__ == "__main__":
    unittest.main()
