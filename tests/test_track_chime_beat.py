import os
import unittest

from research.track_chime.overview.track_chime import phase_step
from research.track_chime.beat.track_chime_beat import (BLOCK, SLOT, FULL_COST, WAITS, encode, gate, outcome,
                              pad, parameters, period, replay, table)


class BeatTests(unittest.TestCase):
    def test_geometry(self):
        self.assertEqual(gate.PERIOD+FULL_COST+sum(map(period, WAITS)), SLOT)
        self.assertEqual({BLOCK*n % 35 for n in range(35)}, set(range(35)))
        self.assertEqual(4*BLOCK % 35, 1)
        for i in range(140):
            self.assertEqual(parameters(i), parameters(i+140))

    def test_subslots(self):
        for n in range(35):
            for s in range(5):
                for mask in range(16):
                    state = s
                    opened = []
                    for j in range(4):
                        phase, r, q = parameters(4*n+j)
                        i = encode(r, state)
                        pulse = bool((mask >> j) & 1)
                        if i == gate.OPEN:
                            opened.append(pulse)
                        label = outcome(i, pulse)
                        self.assertEqual(label == 5, state == 4)
                        result = pad(table(phase, r, q)[label])
                        if state == r and pulse:
                            state = phase_step(state, phase)
                        self.assertEqual(result, encode(q, state))
                    self.assertEqual(len(opened), int(s != 4))
                    self.assertEqual(state, phase_step(s, phase) if any(opened) else s)

    @unittest.skipUnless(os.getenv("TRACK_CHIME_BEAT_FULL"), "million-tick raw replay")
    def test_one_slot(self):
        self.assertEqual(replay(139, 0, "001")[1:], ("01110", 1, False))
        self.assertEqual(replay(139, 0, "")[1:], ("01010", 0, False))
        self.assertEqual(replay(139, 4, "")[1:], ("11101", 4, True))


if __name__ == "__main__":
    unittest.main()
