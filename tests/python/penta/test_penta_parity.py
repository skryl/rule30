import unittest

from research.penta.parity.penta_parity import SOURCE, audit, encode, install, pad
from research.general.rule30.rule30 import words


class ParityTest(unittest.TestCase):
    def test_source(self):
        for w in words(8):
            n = len(pad(w))
            k = 10*n+5
            raw = encode(w)
            self.assertEqual(len(raw), 8*n+4)
            states = list(SOURCE.states(raw, k+4))
            self.assertEqual(states[k], (3, str(w.count("1") % 2)))
            if w.count("1") % 2:
                self.assertEqual(states[-1], states[k])
            else:
                self.assertEqual(states[k+1][1], "")

    def test_full_traces(self):
        for w in words(3):
            result = audit(w)
            n = len(pad(w))
            self.assertEqual(result.alarm, None if w.count("1") % 2 else 42431 + 25350*n)
            self.assertEqual(result.stream, pad(w)+"1")

    def test_causal(self):
        self.assertEqual(audit("101", check_flips=True).phases, (0, 2, 2, 0))
        self.assertEqual(audit("111", check_flips=True).phases, (0, 2, 0, 2))

    def test_width(self):
        for w in ("", "0", "01", "10001"):
            row, _ = install(w)
            self.assertEqual(len(row.data), 13281 + 8085*len(pad(w)))
            self.assertEqual((row.start, len(row.left), row.right), (1, 533, "0"))
        with self.assertRaises(ValueError):
            install("not binary")
