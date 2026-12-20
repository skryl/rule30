"""Independent scans, literal scripts, the four-cold limit and a counterexample."""
import unittest
from itertools import product

from research.general.ring_scan.ring_scan import text
from research.track.spool.second import panels, source, trial
from research.track.spool.track_spool import epoch, X


class Second(unittest.TestCase):
    def test_literal_prefix(self):
        bits = "010101010"
        self.assertEqual(panels(bits, 16, True), panels(bits))
        rows = panels("000000")
        self.assertEqual([text(r.west) for r in rows[:4]], [
            "10111011000111000100", "00010100001010001011",
            "00100101110110001110", "10100010110001010000",
        ])
        self.assertEqual(rows[-1], rows[-3])

    def test_all_five(self):
        for size in range(1, 7):
            for word in product("01", repeat=size):
                bits = "".join(word)
                if bits.count("0") <= 4:
                    for d in range(3):
                        result = list(trial(bits, d))
                        self.assertEqual(len(result), 6 if d else 4)
                        if d:
                            self.assertEqual(result[4][1] == 4, "0" not in bits)
                        self.assertEqual(result[2][1] == 4, bits.count("0") in (0, 3, 4))

    def test_second_readers(self):
        for word in product("01", repeat=5):
            bits = "".join(word)
            if bits.count("0") > 2:
                continue
            for d in range(3):
                expected = list(trial(bits, d))[:4]
                self.assertEqual(list(trial(bits, d, "local")), expected)
                if d <= 1:
                    self.assertEqual(list(trial(bits, d, "transient")), expected)
                for cut in range(6):
                    if bits[:cut].count("0") == 1 or "0" not in bits:
                        self.assertEqual(list(trial(bits, d, "window", cut)), expected)

    def test_exception(self):
        bits = "010101111111"
        command = source(bits, 0)
        for _ in range(14):
            command = epoch(*command)
        self.assertEqual(command, ("".join(X), 4))
        command = source(bits, 1)
        for _ in range(24):
            command = epoch(*command)
        self.assertEqual(command[0], "")


if __name__ == "__main__":
    unittest.main()
