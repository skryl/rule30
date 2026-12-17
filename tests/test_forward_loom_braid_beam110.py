from itertools import product
import unittest

from research.forward_loom_braid.beam110.forward_loom_braid_beam110 import OPS, board, replay


class TestBraidBeam110(unittest.TestCase):
    def test_producer(self):
        states = set()
        for x in range(16):
            trace = replay(f"{x:04b}", ["RULE0"], right="11101", target="10010")
            p, q = trace.stations
            states.add(p)
            self.assertEqual(q, str(110 >> int(p, 2) & 1)+p[2]+"0")
        self.assertEqual(len(states), 8)
        for fix in ("0--", "-0-", "--0"):
            self.assertEqual(replay("0000", ["RULE1"], replace={0: fix}).stations[1][0], "1")

    def test_every_mode(self):
        for cmd, d, k in product(OPS, "01", range(8)):
            s = f"{k:03b}"
            p = [cmd+d]
            trace = replay(s, p, right="1011", east="010", backend="python")
            self.assertEqual(trace.stations[1][1:], s[2]+d)

    def test_substitution(self):
        for s, r in product(range(8), repeat=2):
            program = ["RULE1", "SHIFT0", "AND1", "NOT1", "NAND0", "RULE0"]
            x = replay(f"{s:03b}", program, replace={0: f"{r:03b}"})
            y = replay(f"{r:03b}", program)
            self.assertEqual(x.stations[1:], y.stations[1:])

    def test_queue(self):
        for k in range(8):
            bits = f"{k:03b}"
            p = ["SHIFT"+d for d in bits]+["RULE0"]
            trace = replay("0000", p*32, target="1110011")
            for i in range(32):
                self.assertEqual(trace.stations[4*i+3], bits)
                self.assertEqual(int(trace.stations[4*i+4][0]), 110 >> k & 1)

    def test_layout(self):
        x, y = (board(s, ["RULE1"]) for s in ("0000", "1111"))
        self.assertEqual(x.start, -31)
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b],
                         [0, 6, 11, 12])
        self.assertEqual(replay("0000", []).stations, ("111",))
        with self.assertRaises(ValueError):
            replay("111", ["UNKNOWN0"])


if __name__ == "__main__":
    unittest.main()
