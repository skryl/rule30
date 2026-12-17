from pathlib import Path
import re
import unittest

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_reel_latch.compass_queue_flare_reel_latch import decode, replay


class ReelLatchTests(unittest.TestCase):
    def test_controls(self):
        for m, k in ((0, 0), (3, 5), (113, 359)):
            for cuts in (0, 1, 2):
                r = replay("11", m, k, serial=True, clears=cuts)
                self.assertEqual(r.contacts[-1].tape, "01"*(2-cuts))
                if cuts == 2:
                    self.assertEqual(r.vertical, 5770+22*(m+k+2))
                    self.assertEqual(r.horizontal+1, r.vertical)
                else:
                    self.assertIsNone(r.vertical)
                    self.assertIsNone(r.horizontal)

    def test_same_decoder(self):
        for w in ("0101", "1101", "0111", "1111", "010011"):
            r = replay(w, 1, 2)
            s = replay("101", 1, 2, serial=True)
            self.assertEqual([e.panel for e in r.contacts], [e.panel for e in s.contacts])
            self.assertEqual([e.tape for e in r.contacts],
                             ["0101", "101", "0101", "001", "01", "1",
                              "01", "1", "01", "0", ""])

    def test_reference(self):
        r = replay("11", 4, 8, serial=True)
        s = replay("11", 4, 8, serial=True, backend="python")
        self.assertEqual(r.contacts, s.contacts)
        self.assertEqual(r.clock, s.clock)
        self.assertEqual(r.horizontal, s.horizontal)

    def test_east_open(self):
        # Reconstruct the 14-bit boundary masks in Lean from scratch.
        states = [set() for _ in range(11)]
        stack = [(0, 0x391a)]
        while stack:
            phase, u = stack.pop()
            if u in states[phase]:
                continue
            states[phase].add(u)
            west = int(bit(43+39*(6+phase)))
            for b in (0, 1):
                v = u | (b << 14)
                out = ((v << 1 | west) ^ (v | (v >> 1))) & 16383
                stack.append(((phase+1) % 11, out))
        self.assertEqual({u % 64 for u in states[0]}, {26})
        self.assertEqual({u % 64 for u in states[3]}, {42})
        src = Path(__file__).resolve().parents[3]/"Rule30"/"CompassQueueFlareReelLatchTable.lean"
        masks = re.findall(r"\| \d+ => (0x[0-9a-f]+)", src.read_text())
        self.assertEqual([int(v, 16) for v in masks],
                         [sum(1 << u for u in state) for state in states])

    def test_limits(self):
        self.assertEqual(decode("0000"), (1, "001"))
        self.assertEqual(decode("0010"), (1, "0"))
        for w in ("", "11", "0001", "111111", "11111"):
            with self.assertRaises(ValueError):
                replay(w)
        with self.assertRaises(ValueError):
            replay("1", serial=True)
        with self.assertRaises(ValueError):
            replay("11", -1, serial=True)
        with self.assertRaises(ValueError):
            replay("11", serial=True, clears=3)
