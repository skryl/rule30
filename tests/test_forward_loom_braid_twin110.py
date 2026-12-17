from itertools import product
import unittest

from research.forward_loom_braid.twin110.forward_loom_braid_twin110 import board, replay


class TestBraidTwin110(unittest.TestCase):
    def test_physical_substitutions(self):
        modes = ("COPY", "NOT", "OR", "NOR")
        for mode, prior, k in product(modes, range(8), range(8)):
            op = mode+str(prior & 1)
            trace = replay(f"{prior >> 1:02b}", [op], replace={0: f"{k:03b}"},
                           target="1010", east="011011", right="110", backend="python")
            b, c = (k >> 1) & 1, k & 1
            second = (c, 1-c, b | c, 1-(b | c))[modes.index(mode)]
            self.assertEqual(trace.turns[0].before, f"{prior:03b}")
            self.assertEqual(trace.final, f"{(110 >> k) & 1}{second}")

    def test_logic(self):
        for op, old, k in product(("AND", "NAND"), range(4), range(4)):
            trace = replay(f"{old:02b}", [op], replace={0: f"{k:02b}"})
            self.assertEqual(trace.final, f"{k & 1}{int((k == 3) != (op == 'NAND'))}")

    def test_delayed_nands(self):
        for n in (2, 5, 122):
            program = ["NAND"]*n+["NOR1"]
            for pair, contacts, result in (("00", "111", "00"),
                                           ("01", "101", "10"),
                                           ("11", "011", "10")):
                trace = replay(pair, program, right="11001")
                final = trace.turns[n]
                self.assertEqual((final.tick, final.origin), (n*16, -n*8))
                self.assertEqual((final.inputs, final.outputs), (contacts, result))
            for edit in ("0--", "-0-", "--0"):
                self.assertEqual(replay("00", program, replace={n: edit}).final[0], "1")

    def test_long_mixed_orbit(self):
        program = ["NAND", "COPY1", "NOR0", "OR1", "AND", "NOT0"]*20
        trace = replay("10", program, replace={6*i+2: "0-1" for i in range(20)},
                       target="0011001", east="0101001", right="00101")
        self.assertEqual(len(trace.turns), 120)
        self.assertTrue(all(a.outputs == b.before[:2]
                            for a, b in zip(trace.turns, trace.turns[1:])))

    def test_layout(self):
        program = ["NAND", "NOR1", "AND"]
        x = board("00", program)
        y = board("11", program)
        self.assertEqual(x.start, -99)
        self.assertEqual(len(x.data), 111)
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b],
                         [7, 11])

    def test_empty_and_invalid(self):
        self.assertEqual(replay("10", []).final, "10")
        with self.assertRaises(ValueError):
            replay("10", ["OR"])
        with self.assertRaises(ValueError):
            replay("01", ["NAND"], replace={0: "011"})


if __name__ == "__main__":
    unittest.main()
