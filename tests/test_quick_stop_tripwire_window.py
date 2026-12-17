import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.quick_stop.tripwire_window.quick_stop_tripwire_window import (
    ENTRANCE, MASKS, SINGLE, SWAP, arriving, lean, long_run, packet, tables, write,
)


class TripwireWindowTests(unittest.TestCase):
    def test_table(self):
        frames, _, _ = tables()
        self.assertEqual(len(frames[False, 0][1]), 24)
        self.assertEqual({write(z) for z in frames[False, 22][1]}, {"0", "10"})
        self.assertEqual(len(frames[True, 0][1]), 2*len(MASKS))
        self.assertEqual({write(z) for z in frames[True, 22][1]}, {"10"})
        out = io.StringIO()
        with redirect_stdout(out):
            lean()
        path = Path(__file__).resolve().parents[1] / "Rule30/QuickStopTripwireWindowTable.lean"
        self.assertEqual(out.getvalue(), path.read_text())

    def test_long_orbit(self):
        self.assertEqual(long_run(compare=True), (344, 7644))

    def test_pins(self):
        self.assertEqual(packet(SWAP), ENTRANCE ^ (1 << 25) ^ (1 << 26))
        self.assertEqual(packet(SINGLE), ENTRANCE ^ (1 << 28))
        self.assertEqual(arriving(), (packet(SWAP), 978))

    def test_sufficient_swap(self):
        for word in range(8):
            self.assertEqual(arriving(word)[1], 978 if word == 4 else 1066)
            for b in (0, 1):
                z = packet(SWAP) if b else ENTRANCE
                self.assertEqual(arriving(word, b), (z, 978 if b else 1066))
                # Applying the swap to a late copy advances its alarm.
                # Undoing it in the early copy does not restore the late alarm.
                self.assertEqual(arriving(word, b, reverse=True), (z, 978))


if __name__ == "__main__":
    unittest.main()
