import os
from pathlib import Path
import unittest

from research.track_chime.vane.track_chime_vane import (HEADER, PIN, SLOT, START, digits, east, encode,
                              gate, journey, length, pad, replay, strip, table)


class VaneTests(unittest.TestCase):
    def test_lengths(self):
        self.assertEqual(length(0), 19)
        for h in range(22):
            self.assertEqual(length(h+1), 4*length(h)-23)
        for m in range(10):
            self.assertEqual(length(3*m+7) % 12, 5)
        self.assertEqual(len(digits(0)), 185693)

    def test_terminal(self):
        for b in (0, 1):
            path = list(journey(b))
            self.assertEqual(len(path), 19)
            self.assertEqual(len(path[-1][1]), 10 if b else 1)
        high = list(journey(1))
        for j in range(1, 8):
            p, w = high[2*j]
            self.assertEqual((p, len(w), w[:6]), (0, length(7-j), "001001"))

    def test_single_difference(self):
        x, y = east(0), east(1)
        self.assertEqual(x[:HEADER], strip())
        self.assertEqual((x[PIN-4:PIN+1], y[PIN-4:PIN+1]), ("01100", "01101"))
        self.assertEqual(x[:PIN]+x[PIN+1:], y[:PIN]+y[PIN+1:])
        source = Path(__file__).resolve().parents[3] / "Rule30/TrackChimeVaneContact.lean"
        value = int(source.read_text().split("def strip : Nat := ")[1].split()[0], 0)
        self.assertEqual(value, int(strip()[::-1], 2))

    def test_terminal_registers(self):
        route = table()
        for b in (0, 1):
            s = 0 if b else 3
            self.assertEqual(pad(route[gate.LOW if b else gate.HIGH]), encode(2, True, s))
            for d in (False, True):
                label = gate.BYPASS[encode(2, d, s)]
                self.assertEqual(pad(route[label]), encode(2, not d, s))

    def test_signal(self):
        for b in (0, 1):
            _, contact, alarms = replay(b)
            self.assertEqual(contact, "01010" if b else "01101")
            self.assertFalse(alarms)

    @unittest.skipUnless(os.environ.get("VANE_FULL"), "set VANE_FULL=1 for both full cones")
    def test_alarms(self):
        for b in (0, 1):
            self.assertEqual(replay(b, full=True)[2], () if b else (2*SLOT+START,))


if __name__ == "__main__":
    unittest.main()
