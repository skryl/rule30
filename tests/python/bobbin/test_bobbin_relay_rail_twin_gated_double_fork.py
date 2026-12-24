import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated_double_fork import (
    FORK, PERIOD, Reading, exact, launch, observe, pair, probe, supply,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_double import PHASE
from research.bobbin.relay.bobbin_relay_rail_twin_gated import WIDTH, record
from research.bobbin.relay.bobbin_relay_rail_twin_race import MINUS
from research.bobbin.relay.bobbin_relay_rail_twin_stage import PULSE, _prepare


class DoubleForkTest(unittest.TestCase):
    def test_live_branch(self):
        for a in (0, 1):
            for b in (0, 1):
                with self.subTest(a=a, b=b):
                    row = pair(a, b, 1, 220)
                    _, data = observe(row, 220, 2, 4)
                    s = str(1-b)
                    growth = tuple((m*(1-b), 1-b) for m in range(5))
                    self.assertEqual(data, Reading(b, 1, 1-b, s*2, growth, s*4))
        self.assertEqual(probe(220, 1), (5473, 2792))

    def test_positive_after_decrement(self):
        row = launch(1, 0, 0, 0, 0, 52)
        data = observe(row, 52, 5, 3)[1]
        self.assertEqual(data, Reading(1, 1, 4, "11", ((0, 1), (1, 1), (2, 1), (3, 1)), "111"))

    def test_underflow(self):
        row = launch(1, 0, 0, 0, 0, 57)
        self.assertEqual(observe(row, 57, 0, 2)[1], Reading(1, 0, None, None, (), ""))

    def test_python_reference(self):
        row, bias = exact(0, 0, 0)
        data = observe(row, bias, 1, 2, backend="python")[1]
        self.assertEqual(data, Reading(0, 1, 0, "00", ((0, 0),)*3, "00"))
        self.assertEqual(observe(row, bias, 1, 2)[1], data)

    def test_common_period(self):
        rows = [pair(a, b, 1, 220) for a in (0, 1) for b in (0, 1)]
        for row in rows + [exact(0, 0, 0)[0]]:
            self.assertEqual(row.left, rows[0].left)
            self.assertEqual(len(row.left), PERIOD)
            self.assertEqual((1-row.start-WIDTH-11) % PERIOD, 0)
            self.assertEqual(row.right, "0")
        for row in rows:
            self.assertEqual(row.data[:279-row.start], rows[0].data[:279-row.start])

    def test_independent_inverse_prefix(self):
        x, _, _ = supply(0)
        layer = _prepare(PULSE*91, FORK | MINUS << 11, 11+PERIOD)
        size = WIDTH + 11 + PERIOD
        word = _prepare(PULSE*19 + PHASE, record("10", prepared=False) | layer << WIDTH, size)
        self.assertEqual(x & ((1 << size)-1), word)

    def test_validation(self):
        with self.assertRaises(ValueError):
            exact(1, 2, 1)
        with self.assertRaises(ValueError):
            supply(-1)
        with self.assertRaises(ValueError):
            probe(0, 0)


if __name__ == "__main__":
    unittest.main()
