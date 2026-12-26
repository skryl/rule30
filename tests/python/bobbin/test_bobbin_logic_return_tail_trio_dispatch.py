"""Check all latch and readout links against the five appendants."""
from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_trio import PULSES
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_dispatch import (
    AWAY, EAST, FINISH, FROM, INSIDE, Latch, TO, TOWARD, WEST, WIRE,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_schedule import (
    HISTORIES, QUIET,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def run(path, word):
    out, labels = drive(tuple(map(int, path)), tuple(map(int, word)))
    return ''.join(map(str, out)), ''.join(map(str, labels))


class DispatchTest(unittest.TestCase):
    def test_overwrite(self):
        for old, new in product(range(2), repeat=2):
            path = HISTORIES[new]+FINISH[new]
            probe, word = run(path, WEST[old])
            shift = 0 if old else 3
            self.assertEqual(probe, str(new+shift)+HISTORIES[new][1:]+INSIDE[new])
            self.assertEqual(word, WEST[new])
            self.assertEqual(run(probe, EAST[old]), (path, EAST[new]))
            if new:
                for k in (0, 1, 7):
                    self.assertEqual(run(probe, '1'*(5*k)), (probe, '' if old else '0'*(5*k)))

    def test_terminal(self):
        for bit, wire in enumerate(WIRE):
            self.assertEqual(run(FROM, WEST[bit]), (wire+QUIET, ''))
            self.assertEqual(run(wire+QUIET, EAST[bit]), (TO, ''))
            self.assertEqual(run(wire, TOWARD), (PULSES[2*bit], ''))
            self.assertEqual(run(PULSES[2*bit], AWAY), (wire, ''))

    def test_size(self):
        # The only difference between these inputs is 47 unary units.
        m = Latch()
        for n, expected in [(128, 74130176462229588260), (81, 74130176462229586615)]:
            raw, root = m.seed(n)
            self.assertEqual(raw.length[root], expected)


if __name__ == '__main__':
    unittest.main()
