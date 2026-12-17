import os
import unittest

from research.track_chime.beat.track_chime_beat import outcome
from research.track_chime.trio.track_chime_trio import BLOCK, advance, encode, gate, pad, parameters, replay, table


class TrioTests(unittest.TestCase):
    def test_schedule(self):
        self.assertEqual(BLOCK*8 % 35, 1)
        self.assertEqual({BLOCK*n % 35 for n in range(35)}, set(range(35)))
        for m in range(70):
            self.assertEqual(parameters(m), parameters(m+70))

    def test_requests(self):
        for n in range(35):
            for s in range(4):
                for mask in range(4):
                    state = s
                    opened = []
                    for j in range(2):
                        phase, r, q = parameters(2*n+j)
                        i = encode(r, state)
                        pulse = bool(mask & (1 << j))
                        if i == gate.OPEN:
                            opened.append(pulse)
                        label = outcome(i, pulse)
                        self.assertEqual(label == 5, state == 3)
                        result = pad(table(phase, r, q)[label])
                        if state == r and pulse:
                            state = advance(state, phase)
                        self.assertEqual(result, encode(q, state))
                    self.assertEqual(len(opened), int(advance(s, phase) != s))
                    self.assertEqual(state, advance(s, phase) if any(opened) else s)

    @unittest.skipUnless(os.getenv("TRACK_CHIME_TRIO_FULL"), "million-tick raw replay")
    def test_literal_latch(self):
        self.assertEqual(replay(east="001")[1:], ("01110", 3, False, True))
        self.assertEqual(replay(east="")[1:], ("01010", 2, False, False))


if __name__ == "__main__":
    unittest.main()
