import unittest
from itertools import product

from research.double_relay_bobbin_track.heddle_trio_drive.double_relay_bobbin_track_heddle_trio_drive import TURNS, program, replay, scan


class TestDrive(unittest.TestCase):
    def test_all_laps(self):
        tables = set()
        for digits in product("01", repeat=4):
            bits = "".join(digits)
            tables.add(program(bits))
            rows = replay(bits)
            event = TURNS[bits.index("0")] if "0" in bits else None
            self.assertEqual([i//3 for i, r in enumerate(rows) if r[2] == "11"],
                             [] if event is None else [event])
            for n, (_, tape, _) in enumerate(rows[::3]):
                self.assertEqual(tape, "11" if event is not None and n > event else "01")
        self.assertEqual(len(tables), 16)

    def test_free_tail(self):
        for bits in ("1110", "1111"):
            self.assertEqual(replay(bits), replay(bits, east="10010111", right="1"))

    def test_bounds(self):
        for f, arg in [(program, "000"), (program, "000x"), (scan, "11")]:
            with self.assertRaises(ValueError):
                f(arg)
        with self.assertRaises(ValueError):
            replay("0100", 0)
