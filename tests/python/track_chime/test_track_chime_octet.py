import os
from pathlib import Path
import unittest

from research.track_chime.octet.track_chime_octet import BYPASS, HIGH, LOW, OPEN, certificates, replay
from research.track_chime.octet.track_chime_octet_run import advance, encode, idle, outcome, pad, parameters, table
from research.track_chime.octet.track_chime_octet_run import replay as full


class OctetTests(unittest.TestCase):
    def test_routes(self):
        lean = (Path(__file__).resolve().parents[3] / "Rule30" /
                "TrackChimeOctetCode.lean").read_text()
        paths = tuple(certificates())
        self.assertEqual(len(paths), 15)
        for i, v, _, path in paths:
            name = f"path{v}" if i == OPEN else f"lane{i}"
            self.assertIn(f"private def {name} := {hex(path)}\n", lean)

    def test_raw(self):
        self.assertEqual(replay(OPEN)[1:], ("01111", HIGH))
        self.assertEqual(replay(OPEN, "001")[1:], ("01010", LOW))
        for i, j in BYPASS.items():
            for east in ("", "001"):
                self.assertEqual(replay(i, east)[2], j)

    def test_controller(self):
        for m in range(70):
            self.assertEqual(table(m), table(m+70))
            self.assertNotEqual(idle(m), idle(m+70))
            phase, r, q = parameters(m)
            for d in (False, True):
                for s in range(4):
                    for b in (False, True):
                        i = encode(r, d, s)
                        j = outcome(i, b)
                        self.assertEqual(i == OPEN, not d and s == r)
                        self.assertEqual(j == 5, not d and s == 3)
                        ns = advance(s, phase) if not d and s == r and b else s
                        self.assertEqual(pad(table(m)[j]), encode(q, d ^ bool(m % 2), ns))

    def test_block(self):
        for n in range(70):
            for initial in range(4):
                for mask in range(4):
                    s = initial
                    values = []
                    for j in range(2):
                        m = 2*n+j
                        phase, r, q = parameters(m)
                        i = encode(r, idle(m), s)
                        b = bool(mask & (1 << j))
                        if i == OPEN:
                            values.append(b)
                            if b:
                                s = advance(s, phase)
                        k = pad(table(m)[outcome(i, b)])
                        self.assertEqual(k, encode(q, idle(m+1), s))
                    self.assertEqual(len(values), int(not n % 2 and advance(initial, phase) != initial))
                    self.assertEqual(s, advance(initial, phase) if any(values) else initial)

    @unittest.skipUnless(os.getenv("TRACK_CHIME_OCTET_FULL"), "million-tick raw replay")
    def test_latch(self):
        self.assertEqual(full()[1:], ("01111", 3, False, True))
        self.assertEqual(full(east="001")[1:], ("01010", 2, False, False))


if __name__ == "__main__":
    unittest.main()
