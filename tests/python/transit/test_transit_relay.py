import re
import unittest
from itertools import product

from research.transit.instruction.transit_instruction import ROOT
from research.transit.relay.transit_relay import (LIBRARY, TAGS, State, decode, depths, event,
                           intervention, replay, verify)
from research.transit.sense.transit_sense import advance


class RelayTest(unittest.TestCase):
    def test_entries(self):
        src = (ROOT / "Rule30" / "TransitRelayProgram.lean").read_text()
        rows = re.findall(r"\|\s+(?:[0-9]+|_)\s*=>\s*\((\d+),\s*(0x[0-9a-f]+)\)", src)
        self.assertEqual(LIBRARY, tuple((int(t), int(w, 16)) for t, w in rows))
        self.assertEqual(len(TAGS), 16)
        self.assertEqual(len({t for t, _ in LIBRARY}), 16)
        self.assertEqual(depths(6), (6, 9, 10, 14, 17, 18))

    def test_all_cases(self):
        for g, u, v, t in product(range(16), range(2), range(2), range(2)):
            s = State(u, v, t, 0)
            verify(g, s, "python")
            self.assertEqual(s.program(g) ^ LIBRARY[g][1], 8*u+2*v+t)
            self.assertEqual(s.step(g).rank(g), s.rank(g)+1)
            x = s.program(g)
            delay = LIBRARY[g][0]
            for k in range(1100):
                self.assertEqual(x >> 4 & 2047 == 0x24A, k % 256 == delay)
                self.assertEqual(x >> 4 & 511 == 0x183, k % 256 == delay+3)
                self.assertEqual(event(x), k % 1024 == s.event(g))
                if k == s.event(g):
                    self.assertEqual(1-(x & 1), s.result(g))
                x = advance(x, 1)

    def test_full_state(self):
        for g, u, v, t in product(range(16), range(2), range(2), range(2)):
            s = State(u, v, t, (g+2*u+v+t) % 4)
            x, zero = s.encode(g)
            self.assertEqual(x & 1, 1)
            self.assertEqual(x.bit_length(), zero+23)
            self.assertEqual(decode(x, zero, 3), (g, s))
            y, offset = s.step(g).encode(g)
            self.assertEqual(zero+512, offset)
            self.assertEqual(advance(x << 512, 256), y)

    def test_handoffs(self):
        for g, (lag, _) in enumerate(LIBRARY):
            for h, (next_lag, _) in enumerate(LIBRARY):
                if lag < next_lag:
                    continue
                for u, v, t in product(range(2), repeat=3):
                    s = State(u, v, t, 0)
                    other = State(u, v, s.result(g) ^ (h >> (u+2*v) & 1), 0)
                    self.assertEqual(advance(s.program(g), lag-next_lag), other.program(h))
        replay(3, "python")

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_native(self):
        replay(7)
        for g, u, v, t in product(range(16), range(2), range(2), range(2)):
            s = State(u, v, t, 0)
            verify(g, s)
            b = s.result(g)
            self.assertEqual(intervention(g, s), (b, 1-b))


if __name__ == "__main__":
    unittest.main()
