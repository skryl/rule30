"""Independently check the wire search, translation and continuous readout."""
from itertools import product
import json
import unittest

from research.general.rule30.rule30 import Row, words
from research.general.counted.wire import A, B, CLOCK, CODE, OFFSET, PATTERN, ROOT, discover, encode, observe, rings, signature


class WireTests(unittest.TestCase):
    def test_search(self):
        result = json.loads((ROOT / "results/wire.json").read_text())
        self.assertEqual(result["tested"], 2097150)
        self.assertEqual((result["short"], result["long"], result["clock"]), (A, B, CLOCK))
        self.assertEqual((result["offset"], result["patterns"]), (OFFSET, PATTERN))
        for backend in ("scalar", "auto"):
            row = discover(backend=backend)
            self.assertEqual(row, dict(result, backend=row["backend"]))

    def test_rings(self):
        for ticks in (1, 5, 12):
            rows = rings(10, ticks)["rings"]
            for n, row in enumerate(rows, 1):
                good = {w for w in words(n) if len(w) == n and signature(w, ticks) is not None}
                self.assertEqual(set(row), good)
                self.assertEqual(len(row), len(good))
        self.assertEqual(signature(A, 12), signature(B, 12))

    def test_seams(self):
        for u, v, w in product([A, B], repeat=3):
            x = Row(u+v+w)
            samples = list(x.cone(12, 11+len(u), 12))
            self.assertEqual(samples[12], tuple(map(int, u)))

    def test_detectors(self):
        for past, current, future in product(CODE, repeat=3):
            x = Row(CODE[past]+CODE[current]+CODE[future], -48)
            for t, bits in enumerate(x.cone(OFFSET, OFFSET+8, CLOCK-1)):
                window = "".join(map(str, bits))
                if t == 0:
                    self.assertEqual(PATTERN[current], window)
                else:
                    self.assertNotIn(window, PATTERN.values())

    def test_read(self):
        for word in words(6):
            self.assertEqual(list(observe(word)), [(CLOCK*k, c) for k, c in enumerate(word+"_")])

    def test_entire_tape(self):
        word = "01101"
        x = encode(word)
        for t, row in enumerate(x.cone(-48*6, 95, CLOCK*6)):
            if t % CLOCK:
                continue
            for k in range(-1, 7):
                index = t//CLOCK + k
                c = word[index] if 0 <= index < len(word) else "_"
                self.assertEqual(row[48*(6-k):48*(7-k)], tuple(map(int, CODE[c])))
