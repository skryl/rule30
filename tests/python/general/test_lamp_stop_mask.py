"""Fixed mask, ordinary trit run, and separate one-site comparison."""
import unittest

from research.general.lamp_stop import mask
from research.general.rule30.rule30 import words
from research.track.spool.track_spool import X


class LampStopMask(unittest.TestCase):
    def test_live_and_dead_words(self):
        for w in words(2):
            for positive in (True, False):
                info = mask.replay("01", w, [1, 4], positive, periods=2)
                self.assertEqual(info.commands, 6*len(w)+8)
                self.assertEqual(info.leading, w)
                self.assertEqual(bool(info.hits), (w[1:2] == "1") == positive)
                self.assertIsNone(info.changed)

    def test_singleton_causality(self):
        cold = mask.replay("01", "101", [1], edit=1)
        self.assertEqual(cold.substitution, (X[0]+X[1]+X[0]+X[0]+X[1], 0))
        self.assertFalse(cold.hits)
        self.assertEqual(cold.changed, (5637, 5654, 5671))
        hot = mask.replay("1100", "01001", [1], edit=1)
        self.assertEqual(hot.hits, (9093, 9110, 9127))
        self.assertFalse(hot.changed)

    def test_saturation(self):
        for w in ("00", "01", "10", "11"):
            for k in (0, 1):
                a = mask.replay("1", w, [0, 1], edit=k)
                self.assertEqual(bool(a.hits), "1" in w)
                self.assertEqual(bool(a.changed), w[k] == "0" or w[1-k] == "1")
        off = mask.replay("", "10", [1], False, edit=0)
        self.assertEqual(off.hits, off.changed)
        self.assertEqual(off.substitution, (X[0], 0))

    def test_one_data_command(self):
        for i, b in enumerate("1010"):
            a = mask.program("001", "1010", [1, 2], True)
            w = "1010"[:i]+str(1-int(b))+"1010"[i+1:]
            c = mask.program("001", w, [1, 2], True)
            self.assertEqual(len(a), len(c))
            self.assertEqual([j for j, (x, y) in enumerate(zip(a, c)) if x != y], [6+6*i])
        self.assertEqual(mask.program("01", "100", [], False),
                         mask.program("10", "100", [], False))

    def test_bad_input(self):
        for payload, w, m in (("2", "0", [0]), ("01", "x", []), ("01", "11", [-1])):
            with self.assertRaises(ValueError):
                mask.program(payload, w, m, True)
        with self.assertRaises(ValueError):
            mask.replay("", "", [], edit=0)


if __name__ == "__main__":
    unittest.main()
