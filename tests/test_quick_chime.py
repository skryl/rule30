from pathlib import Path
import random
import unittest

from research.hidden_tile.oak_detector.hidden_tile_oak_detector import wave
from research.quick.chime.quick_chime import WIDTH, TAPS, certificate, reports


class EarTests(unittest.TestCase):
    def test_threshold(self):
        word = ["0"]*WIDTH
        for i, b in TAPS.items():
            word[i] = str(b)
        word = "".join(word)
        self.assertEqual(len(TAPS), 277)
        self.assertEqual(tuple(reports(word[:-1])), ())
        self.assertEqual(tuple(reports(word)), (149217,))
        for i in TAPS:
            x = word[:i]+str(1-int(word[i]))+word[i+1:]
            self.assertEqual(tuple(reports(x)), ())
        with self.assertRaises(ValueError):
            tuple(reports("1x"))

    def test_arbitrary_fillings(self):
        marks = [0, 1, 1, 1, 0, 1, 0, 0, 1, 1]
        waves = ["".join(wave(b, i) for i in range(121715)) for b in (0, 1)]
        rng = random.Random(410)
        for end in ("0", "1", None):
            x = end*(9184+149221*len(marks)) if end else (
                f"{rng.getrandbits(9184+149221*len(marks)):0{9184+149221*len(marks)}b}")
            bits = bytearray(x, "ascii")
            for j, b in enumerate(marks):
                t = 9184+149221*j
                bits[t:t+121715] = waves[b].encode()
            self.assertEqual(list(reports(bits.decode())), [9228+149221*j for j in (2, 3, 9)])

    def test_certificate(self):
        text = (Path(__file__).resolve().parents[1]/"Rule30"/"QuickChimeGap.lean").read_text()
        for table in certificate():
            self.assertIn(table, text)
