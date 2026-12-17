import os
import unittest

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, generations
from research.hidden_tile.holly_apex_residue.hidden_tile_holly_apex_residue import (
    KEEP, SHIFT, SPLIT, TABLE, detect, phases, program, replay, source,
)
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import PROBES
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import geometry


class ResidueTest(unittest.TestCase):
    def test_two_words(self):
        states = set()
        signatures = set()
        for a in range(5):
            for b in range(5):
                u, v = "010"*a, "100"*b
                tape = source(u, v)
                trace = list(generations(tape, 14))
                self.assertEqual(trace[3][2], State((a+b) % 5, (a,)))
                drains = TABLE[a][b] == "1"
                self.assertEqual(not trace[-1][1], drains)
                labels = phases(program(u, v))
                self.assertEqual(labels[-1] == 5, drains)
                states.add(labels[-2])
                signatures.add(TABLE[a][b:]+TABLE[a][:b])
        self.assertEqual(states, set(range(16)))
        self.assertEqual(len(signatures), 16)

    def test_geometry_and_wraparound(self):
        self.assertEqual(geometry(KEEP), (3179, 40099))
        self.assertEqual(geometry(SHIFT), (3179, 40099))
        self.assertEqual(geometry(SPLIT), (3180, 40100))
        self.assertEqual(phases(program("101"*41, "1101"*21))[-2:],
                         phases(program("11", "111"))[-2:])

    def test_window(self):
        samples = list("0111001"+"0"*38111)
        for j in PROBES[:42]:
            samples[j] = "1"
        self.assertEqual(detect("".join(samples)), ())
        samples[-1] = "1"
        self.assertEqual(detect("".join(samples)), (0,))
        self.assertEqual(detect("".join(samples[:-1])), ())

    @unittest.skipUnless(os.getenv("APEX_RESIDUE_FULL"), "longer raw Rule 30 replays")
    def test_raw(self):
        for u, v in (("", ""), ("0", "1"), ("1", "01"), ("1", "11")):
            answer = TABLE[u.count("1")][v.count("1")] == "1"
            for toggle in (False, True):
                report = replay(u, v, toggle=toggle)
                self.assertEqual(report.pin, answer)
                self.assertEqual(report.pin_time, 40099*(len(u)+len(v))+79637)
                self.assertEqual(report.hits, (report.pin_time+2678,) if answer ^ toggle else ())
                self.assertGreater(report.candidates, 1)


if __name__ == "__main__":
    unittest.main()
