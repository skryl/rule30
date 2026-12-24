import unittest

from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_fork import (
    JOINT, code, source, train, verify,
)
from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_reload import gate
from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_scan import replay


class ForkTest(unittest.TestCase):
    def test_shared_periodic_bank(self):
        arms = ("01234", "43210")
        period = code(JOINT, train(5))
        base = len(source(arms, 0, False))
        for k in range(11):
            self.assertEqual(code(JOINT, train(k)), (period * 3)[:274 * k])
            x = source(arms, k, False)
            y = source(arms, k, True)
            self.assertEqual(len(x), base + 1370 * k)
            self.assertEqual(len(x), len(y))
            self.assertEqual([i - len(x) for i, (a, b) in enumerate(zip(x, y)) if a != b],
                             [-7, -2])
            for bit in (False, True):
                verify(arms, k, bit)

    def test_reload_both_pairs(self):
        pairs = ((0, 1), (2, 3))
        bodies = ("1", "4")
        arms = tuple(gate(pair, body) for pair, body in zip(pairs, bodies))
        for bit in (False, True):
            for side, k in enumerate((5, 8)):
                row = list(replay(source(arms, k, bit), 13))[-1]
                value = pairs[bit][side]
                self.assertEqual(row.rear, (1 + value) % 5)
                self.assertEqual(row.labels, bodies[bit] + "3" * (4 * value))


if __name__ == "__main__":
    unittest.main()
