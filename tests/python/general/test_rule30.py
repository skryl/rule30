"""Check the reference dynamics without a solver or a native executable."""

import unittest

from research.general.rule30.rule30 import Program, Row, compile_trace, latch_input, latch_samples, pack, words


class DynamicsTest(unittest.TestCase):
    def test_local_rule(self):
        for i in range(8):
            row = Row(format(i, "03b"), -1)
            self.assertEqual(list(row.cone(0, 0, 1))[1], ((30 >> i) & 1,))

    def test_oriented_periods(self):
        x = Row("11", -1, "001", "10")
        self.assertEqual("".join(str(x[i]) for i in range(-7, 5)), "100100111010")
        self.assertEqual(list(x.cone(0, 0, 5)), [v[3:4] for v in x.cone(-3, 4, 5)])

    def test_source(self):
        p = Program(("11", ""))
        self.assertEqual(list(p.states("1", 3)), [(0, "1"), (1, "11"), (0, "1"), (1, "11")])
        self.assertEqual(list(p.states("01", 5)), [(0, "01"), (1, "1"), (0, "")])
        self.assertEqual(list(p.states("", 6)), [(0, "")])

    def test_all_short_traces(self):
        for s in words(8):
            row = compile_trace(s)
            trace = "".join(str(c) for c, in row.cone(0, 0, max(0, len(s)-1)))
            self.assertEqual(trace[:len(s)], s)

    def test_reader_stop(self):
        for w in words(5):
            row = compile_trace(pack(w))
            times = list(row.cone(-1, 0, 2*len(w)))
            self.assertEqual(times.index((0, 1)), 2*len(w))
            self.assertEqual("".join(str(c) for _, c in times[:-1:2]), w)

    def test_latch(self):
        for w in words(6):
            row = latch_input(w)
            data = "".join("0"+b+b+"0" for b in w) + "0"
            trace = "".join(str(c) for c, in row.cone(0, 0, len(data)+10))
            self.assertEqual(trace, data+"1"*11)
            obs = list(latch_samples(w, 12))
            for appendant in ("1", "11", "11111"):
                expected = [s[:1] for _, s in Program((appendant,)).states(w, 12)]
                self.assertEqual(obs, expected)

    def test_invalid_inputs(self):
        for f in (lambda: Program(()), lambda: Row("1", left=""),
                  lambda: compile_trace("a"), lambda: list(words(-1))):
            with self.assertRaises(ValueError):
                f()
