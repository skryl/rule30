import itertools
import unittest

from research.bobbin.relay import bobbin_relay_rail_twenty_three_logic_flow as flow


class FlowTest(unittest.TestCase):
    def test_all_instruction_layouts(self):
        for code in range(16):
            flag = f"{code:04b}"
            for digits in itertools.product("012", repeat=4):
                charge = "".join(digits)
                a = flow.instruction(charge, flag, 0)
                b = flow.instruction(charge, flag, 1)
                self.assertEqual((len(a), len(b)), (5308, 5308))
                x, y = (int(w[::-1], 2) for w in (a, b))
                for _ in range(2):
                    x ^= (x << 1) | (x << 2)
                    y ^= (y << 1) | (y << 2)
                self.assertEqual(x ^ y, 1 << 985)
                self.assertEqual((x >> 985) & 1, 0)

    def test_independent_data_and_reuse(self):
        program = [flow.Inst(k, "1221", "0110") for k in "xyxy"]
        cold = flow.seed(program, dict(x=False, y=False))
        self.assertEqual(len(cold.data), 21259)
        self.assertEqual(cold.start, -14557)
        for key in "xy":
            warm = flow.seed(program, {k: k == key for k in "xy"})
            flips = [cold.start+i for i, (a, b) in enumerate(zip(cold.data, warm.data))
                     if a != b]
            self.assertEqual(flips, sorted(flow.site(program, j)
                                           for j, k in enumerate("xyxy") if k == key))

    def test_raw_reports(self):
        # First charge is XOR, next control is NAND, then test that new control.
        op = [flow.Inst("b", "1221", "1110"), flow.Inst("c", "1121", "0110")]
        for start, b, c in itertools.product((0, 1), repeat=3):
            data = dict(b=b, c=c)
            row = flow.seed(op, data, start)
            _, found = flow.read(row, len(op))
            expect = (0, start ^ b, (start ^ b) + (not (start and b) and not c))
            self.assertEqual(found, "".join(str(int(n == 0)) for n in expect))

    def test_signed_and_empty(self):
        for start in (0, 1):
            up = flow.Inst(0, "2222", "0110")
            down = flow.Inst(0, "0000", "1001")
            p = [up, up, down, down]
            data = {0: True}
            self.assertEqual(flow.read(flow.seed([], {}, start), 0)[1], "1")
            self.assertEqual(flow.read(flow.seed(p, data, start), 4)[1], "10001")
            with self.assertRaisesRegex(ValueError, "underflow"):
                list(flow.states([down], data, start))


if __name__ == "__main__":
    unittest.main()
