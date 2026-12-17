from itertools import product
import unittest

from research.forward_loom_braid.scan.forward_loom_braid_scan import COMMAND, board, replay, rule110


class TestBraidScan(unittest.TestCase):
    def test_commands(self):
        for mode, i in product(COMMAND, range(16)):
            bits = f"{i:04b}"
            a, b, c, s = map(int, bits)
            d, p = {"scan": (b, c), "feed": (rule110(a, b, c), c),
                    "count": ((a and not b) if c else a ^ b, c or not b),
                    "half": (not a or (b and c), b and not c)}[mode]
            with self.subTest(mode=mode, bits=bits):
                trace = replay(bits, [mode], target="101", east="011", right="110",
                               backend="python")
                self.assertEqual(trace.stations[1], f"{int(d)}{int(p)}{s}")

    def test_entire_line(self):
        bits = "1001110100110101"*20
        trace = replay(bits, east="1001100", right="1101001")
        expected = "".join("01110110"[int(bits[i:i+3], 2)] for i in range(len(bits)-3))
        self.assertEqual(trace.output, expected)
        self.assertEqual(trace.stations, tuple(bits[i:i+3] for i in range(len(bits)-2)))

    def test_independent_inputs(self):
        x = board("0001101")
        y = board("1111101")
        self.assertEqual(x.start, -96)
        self.assertEqual(len(x.data), 103)
        self.assertEqual([x.start+i for i, (u, v) in enumerate(zip(x.data, y.data)) if u != v],
                         [0, 3, 6])
        for i, port in enumerate("abc"):
            z = replay("0001101", flip=(0, port))
            w = replay("0001101"[:i]+"1"+"0001101"[i+1:])
            self.assertEqual(z, w)

    def test_both_survive(self):
        for pair in ("00", "01", "10", "11"):
            trace = replay(pair+"0"*121, ["count"]*120, right="110")
            self.assertEqual(trace.stations[::4], (pair+"0",)*31)

    def test_reread(self):
        for i in range(16):
            bits = f"{i:04b}"+"0"
            a, b, c, s, _ = map(int, bits)
            d = rule110(a, b, c)
            trace = replay(bits, ["feed", "scan"], backend="python")
            self.assertEqual(trace.output, f"{d}{rule110(d, c, s)}")

    def test_empty(self):
        self.assertEqual(replay("101").stations, ("101",))


if __name__ == "__main__":
    unittest.main()
