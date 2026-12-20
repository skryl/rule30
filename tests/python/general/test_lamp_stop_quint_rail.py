"""Bidirectional live links between Boolean gates and clock-rail counts."""

import unittest
from unittest.mock import patch

from research.general.lamp_stop import quint_rail as rail
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN, _inverse_python


def script(text):
    return tuple(map(rail.parse, text.split()))


class Rail(unittest.TestCase):
    @patch.object(rail, "_inverse", _inverse_python)
    def test_shortest_return(self):
        jobs = script("R:")
        self.assertEqual(list(rail.path(jobs)), [(0, 0), (17, -21)])
        for b in (0, 1):
            data = rail.replay(jobs, b, j=-33, east="01011", backend="python")
            self.assertEqual((data.inputs, data.commands), (f"{b}1", str(1-b)))

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_marker_in_both_polarities(self):
        for j in (18, -7):
            for op in (0, 1):
                jobs = (rail.Rail(str(op)),)
                rows = [rail.install(jobs, b, j=j, east="1111011") for b in (0, 1)]
                a, c = rows
                self.assertEqual((a.start, a.left, a.right), (c.start, c.left, c.right))
                self.assertEqual([a.start+i for i, (x, y) in enumerate(zip(a.data, c.data,
                                                                            strict=True))
                                  if x != y], [j-4])
                for b in (0, 1):
                    for flip in (None, 0):
                        r = rail.replay(jobs, b, j=j, east="1111011", flip=flip)
                        self.assertEqual(r.inputs, f"{b}{b ^ op ^ int(flip is not None)}")
                        self.assertEqual(r.commands, str(1-b))

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_arithmetic_and_reset(self):
        jobs = script("XOR:1 R:1++-- XOR:1 R:1+-")
        expected = [("10101", "0101"), ("11010", "0010"), ("10010", "0110"),
                    ("10110", "0100"), ("10100", "0101")]
        for flip, pair in zip((None, 0, 1, 2, 3), expected, strict=True):
            r = rail.replay(jobs, 1, flip=flip)
            self.assertEqual((r.inputs, r.commands), pair)
        for program, value in (("R:1++-- XOR:1 R:1++-", "0100"),
                               ("R:+??!", "01"), ("R:1!1", "00")):
            self.assertEqual(rail.replay(script(program)).inputs, value)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_all_time_alarm_sample(self):
        jobs = script("XOR:1 R:1 XOR:1 R:1")
        for flip in (None, 0, 1):
            r = rail.replay(jobs, 1, alarm=True, scan=True, flip=flip)
            self.assertEqual(r.date, 100201)
            self.assertEqual(r.hits, (r.date,) if flip is None else ())


if __name__ == "__main__":
    unittest.main()
