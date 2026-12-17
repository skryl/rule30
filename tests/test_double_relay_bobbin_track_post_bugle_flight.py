import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay_bobbin_track.post_bugle_flight.double_relay_bobbin_track_post_bugle_flight import HOP, OFFSET, PERIOD, board, listen, replay
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.beacon.tag_relay_apex_beacon import word


class FlightTests(unittest.TestCase):
    def test_marker(self):
        z = ["0"]*OFFSET
        for j in (0, HOP, HOP+1):
            z[j] = "1"
        self.assertEqual(listen("".join(z)+word()), (0,))
        for j in (0, HOP, HOP+1):
            z[j] = "0"
            self.assertEqual(listen("".join(z)+word()), ())
            z[j] = "1"

    def test_invalid(self):
        with self.assertRaises(ValueError):
            board(0, 0, 1)
        with self.assertRaises(ValueError):
            board(1, 0, 1, rounds=1)
        with self.assertRaises(ValueError):
            board(3, 0, 2)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_gate(self):
        for a in (0, 1):
            for b in (0, 1):
                flight = replay(1, a, b, east="110110")
                self.assertEqual(flight.starts, (HOP+482,) if a and b else ())
                self.assertEqual(flight.launched, f"01{a}0{b}")
        x, y = board(1, 1, 1), board(1, 0, 0)
        self.assertEqual(tuple(x.start+i for i, (a, b) in enumerate(zip(x.data, y.data))
                               if a != b), (163, 165))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_intervention(self):
        for a in (0, 1):
            flight = replay(3, a, 1, rounds=3, edit=True)
            self.assertEqual(flight.gates[0], f"0110{a}")
            self.assertEqual(flight.gates[1:], (f"0110{1-a}",)*3)
            self.assertEqual(flight.starts, () if a else (193562, 193562+PERIOD))


if __name__ == "__main__":
    unittest.main()
