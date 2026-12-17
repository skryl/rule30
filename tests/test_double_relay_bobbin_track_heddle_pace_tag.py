from itertools import product
import unittest

from research.double_relay_bobbin_track.heddle_pace.double_relay_bobbin_track_heddle_pace import board
from research.double_relay_bobbin_track.heddle_pace_tag.double_relay_bobbin_track_heddle_pace_tag import receive, replay
from research.general.orbits.orbits import sample


class TestPaceTag(unittest.TestCase):
    def test_both_passes(self):
        for digits in product("01", repeat=3):
            bits = "".join(digits)
            got = replay(bits)
            self.assertEqual(got, replay(bits, east="11100010", right="1"))
            self.assertEqual("".join(v for _, v, _ in got),
                             "".join("10" if a == "1" else "010" for a in bits))
            for i, a in enumerate(bits):
                times = [t for t, _, parent in got if parent//2 == i]
                self.assertEqual(times[0], 23+22*i+11*bits[:i].count("0"))
                self.assertEqual(len(times), 3-int(a))

    def test_every_generated_head(self):
        for digits in product("01", repeat=3):
            bits = "".join(digits)
            x = board(bits)
            for t, value, _ in replay(bits):
                for u in "01":
                    _, cells = sample(x, [(t+j, 3, 1) for j in range(2, 11)],
                                      flip=(t, 5) if u != value else None)
                    self.assertEqual("".join(cells) == "000000001", u == "1")

    def test_incomplete(self):
        _, rows = sample(board("000"), [(t, -1, 7) for t in range(111)])
        with self.assertRaises(ValueError):
            receive(rows)
