"""Independent decisions across a delayed cyclic tag read."""

from itertools import product
import unittest
import os

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_bridge.hidden_tile_holly_bridge import ENCODE, board, commands, replay, seed, source
from research.hidden_tile.holly_six.hidden_tile_holly_six import TAPES
from research.general.orbits.orbits import EXE


class Source(unittest.TestCase):
    def test_all_pairs(self):
        for n in range(5):
            for bits in product("01", repeat=n):
                blocks = "".join(bits)
                drain = 2+3*n
                fs = commands(blocks, drain+10)
                for i, delay in enumerate((0, 1, 4, None)):
                    pair = format(i, "02b")
                    self.assertEqual(len(seed(pair, blocks)), drain)
                    states = [ENCODE[i]]
                    for f in fs:
                        states.append(f[states[-1]])
                    tapes = source(pair, blocks, len(fs))
                    self.assertNotIn(4, states[:drain])
                    self.assertEqual(tuple(TAPES[s] for s in states[drain:]), tapes[drain:])
                    if delay is None:
                        self.assertNotIn("", tapes)
                    else:
                        self.assertEqual(tapes.index(""), drain+delay)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Orbit(unittest.TestCase):
    def test_older_one(self):
        low = board("00", "1", 3)
        high = board("11", "1", 3)
        self.assertEqual(low.start, high.start)
        self.assertEqual([low.start+j for j, (a, b) in enumerate(zip(low.data, high.data)) if a != b],
                         [73, 78])
        trace = replay("11", "1", 3)
        self.assertEqual(trace.crossings, ("111",))
        self.assertEqual(trace.alarms, ())

    def test_older_zero(self):
        trace = replay("10", "0", 3)
        self.assertEqual(trace.crossings, ("001",))
        self.assertEqual(trace.tapes[2], "00001")
        self.assertEqual(trace.alarms, ())

    @unittest.skipUnless(os.getenv("HOLLY_BRIDGE_FULL"), "long dual clock replay")
    def test_flip(self):
        for d in "01":
            turns = 7+3*int(d)
            live = replay("11", d, turns)
            changed = replay("11", d, turns, flip=0)
            start = 1121+69537*(turns-1)
            self.assertEqual(live.alarms, ())
            self.assertEqual(changed.alarms, (start,))
            self.assertEqual([k for k, (a, b) in enumerate(zip(live.sensor, changed.sensor))
                              if a != b], [start+326])


if __name__ == "__main__":
    unittest.main()
