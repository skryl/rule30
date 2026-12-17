import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_four_ring.hidden_tile_holly_four_ring import advance
from research.hidden_tile.holly_four_station.hidden_tile_holly_four_station import NIBBLES, PERIOD, PIN
from research.hidden_tile.holly_four_tag.hidden_tile_holly_four_tag import PROGRAM, decode, initial, replay
from research.general.orbits.orbits import EXE


class TagTests(unittest.TestCase):
    def test_words(self):
        self.assertEqual([decode(f"{v:04b}") for v in NIBBLES],
                         ["10", "110", "0", "0110", "", "00", "1110", "010"])
        for v in NIBBLES:
            slots = f"{v:04b}"
            word = decode(slots)
            states = PROGRAM.states(word, 1, (5-len(word)) % 3)
            actual = decode(advance(slots, "N"))
            self.assertEqual(actual, list(states)[-1][1])

    def test_errors(self):
        for b, n in ((1, 0), (-1, 1), (2, 2)):
            with self.assertRaises(ValueError):
                initial(b, n)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class TagReplayTests(unittest.TestCase):
    def test_one_bit(self):
        x, y = initial(1, 4), initial(0, 4)
        self.assertEqual((x.start, len(x.data), x.left, x.right),
                         (y.start, len(y.data), y.left, y.right))
        self.assertEqual([x.start+j for j, (a, b) in enumerate(zip(x.data, y.data)) if a != b],
                         [PIN])
        self.assertEqual((x[PIN], y[PIN]), (0, 1))
        live, dead = replay(1), replay(0)
        self.assertEqual(live.tapes, ("10", "0110", "110", "10", "0110"))
        self.assertEqual(dead.tapes, ("00", "0", "", "", ""))
        self.assertEqual(live.starts, ())
        self.assertEqual(dead.starts, (76027, 145564, 215101))
        self.assertEqual(live.column[:-PERIOD], live.column[PERIOD:])
        self.assertEqual([(j, a, b) for j, (a, b) in enumerate(zip(live.column, dead.column))
                          if a != b], [(76353, "1", "0"), (145890, "1", "0"), (215427, "1", "0")])


if __name__ == "__main__":
    unittest.main()
