import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated import (
    CODES, WIDTH, alarm, initial, monitor, observe, record,
)


class GatedTest(unittest.TestCase):
    def test_literal_operands(self):
        base = record("00")
        self.assertEqual(record("10") ^ base, 3 << 156)
        self.assertEqual(record("01") ^ base, 3 << (979 + 156))
        self.assertEqual(base & (record("11") ^ base), 0)
        self.assertEqual(record("11") ^ base, (3 << 156) | (3 << 1135))
        x, y = (initial(b, CODES) for b in (0, 1))
        self.assertEqual(x.left, y.left)
        self.assertEqual(int(x.data, 2) ^ int(y.data, 2), 4)
        self.assertEqual(len(x.left), WIDTH)

    def check_trace(self, b, program, length, backend="auto"):
        row = initial(b, program)
        engine, data = observe(row, length, backend=backend)
        _, probes = monitor(row, length, backend=backend)
        i = 0
        for j in range(length):
            c, d = map(int, program[j] if j < len(program) else "11")
            u = 1 - b*c
            v = 1 - u*d
            credit = i + u + 1 - v
            stage = data[j]
            self.assertEqual(stage.before, (i, b))
            self.assertEqual(stage.first_gate, (i, u))
            self.assertEqual(stage.second_gate, (i + u, v))
            self.assertEqual(stage.before_debit, (credit, v))
            self.assertEqual(stage.raw_word, record(f"{c}{d}", prepared=False))
            self.assertEqual(probes[j], "1" if credit else "0")
            if not credit:
                self.assertEqual(len(data), j + 1)
                break
            i, b = credit - 1, v
        return engine, data

    def test_all_commands_both_markers(self):
        for b in (0, 1):
            for code in CODES:
                with self.subTest(b=b, code=code):
                    self.check_trace(b, [code], 3)

    def test_preserve_and_reread(self):
        for marker in ("00", "01"):
            for code in CODES:
                with self.subTest(marker=marker, code=code):
                    self.check_trace(0, ["01"]*3 + [marker, code], 7)

    def test_two_cell_change(self):
        x, y = (initial(0, ["01"]*3 + [code]) for code in ("00", "01"))
        self.assertEqual(x.left, y.left)
        self.assertEqual(int(x.data, 2) ^ int(y.data, 2), 3 << (22 + 3*WIDTH + 1135))
        self.assertEqual(monitor(x, 8)[1], "11111110")
        self.assertEqual(alarm(7), (10909, -4776))
        self.assertEqual(monitor(y, 8)[1], "11111111")

    def test_python_reference(self):
        args = (0, ["01", "00"], 4)
        self.assertEqual(self.check_trace(*args, backend="python")[1],
                         self.check_trace(*args)[1])

    def test_validation(self):
        with self.assertRaises(ValueError):
            initial(2)
        with self.assertRaises(ValueError):
            initial(0, period=())
        with self.assertRaises(ValueError):
            record("012")
        with self.assertRaises(ValueError):
            observe(initial(0), 0)


if __name__ == "__main__":
    unittest.main()
