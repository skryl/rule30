import os
import unittest

from research.hidden_tile.holly_apex_retry.hidden_tile_holly_apex_retry import (
    APPEND, PROBES, VALUES, detector, fields, replay, source, table, update,
)
from research.general.orbits.orbits import sample
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST, compile, geometry, station
from research.tag_relay_apex.overview.tag_relay_apex_lane import board


class RetryTests(unittest.TestCase):
    def test_launch(self):
        for i, v in enumerate(VALUES):
            row = board(i, right="1001")
            _, (packet, prefix) = sample(row, [(662, -645, 400), (2115, -884, 1)])
            self.assertEqual(fields(packet), (v, v == 14, v == 15))
            self.assertEqual(prefix, str(int(v == 15)))

    def test_compiler(self):
        seen = set()
        for op in APPEND:
            for t in range(13):
                for b in (True, False):
                    f = table(op, t, b)
                    if f in seen:
                        continue
                    seen.add(f)
                    script = compile(f)
                    self.assertEqual(geometry(script), (43639, FULL_COST))
                    self.assertEqual(tuple(station(script, i) for i in range(16)), f)

    def test_source(self):
        for op in APPEND:
            for v in (*range(12), 14, 15):
                for b in (True, False):
                    w = "0"+"1"*12 if v == 14 else "" if v == 15 else "1"*(v+1)
                    q = v
                    for t in range(13):
                        q = update(op, t, q, permit=b)
                        w = source(w, op, t)
                        self.assertEqual(q == 14, w.startswith("0"))
                        self.assertEqual(q == 15, not w and b)
                        self.assertEqual(q == 13, not w and not b)
                        self.assertLessEqual(len(w), 25)
                    if w:
                        self.assertEqual("0"+"1"*12 if q == 14 else "1"*(q+1), w)

    def test_recovery(self):
        for op in APPEND:
            for t in range(13):
                for v in (13, 15):
                    self.assertEqual(update(op, t, v), 15)
                    self.assertEqual(update(op, t, v, permit=False), 13)

    def test_detector(self):
        word = "0111001"+"1"*(PROBES[-1]-6)
        self.assertEqual(list(detector(word+"00"+word)), [0, len(word)+2])
        self.assertEqual(list(detector(word[:-1])), [])
        self.assertEqual(list(detector(word[:-1]+"0")), [])
        self.assertTrue(all(any(d+22 <= j <= d+422 for j in PROBES)
                            for d in (1, 66, 67, 146771)))

    @unittest.skipUnless(os.getenv("APEX_RETRY_FULL"), "long exact light cone")
    def test_suppressed_then_firing(self):
        self.assertEqual(replay()[1], [0, 13, 13, 15])


if __name__ == "__main__":
    unittest.main()
