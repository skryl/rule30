"""Two actual controller check arrays with a single live broadcast bit."""
import unittest

from research.general.grid_revisit import grid_revisit_phase_wheel as wheel
from research.general.lamp_stop import bank


class LampStopBank(unittest.TestCase):
    def test_shared_suffix(self):
        left, right = bank.program(0), bank.program(1)
        self.assertEqual(len(left), 72)
        self.assertNotEqual(left[:8], right[:8])
        self.assertEqual(left[8:], right[8:])
        with self.assertRaises(ValueError):
            bank.program(2)

    def test_phases(self):
        for y in (0, 1):
            for edit in (False, True):
                state = 3
                code = bank.program(y)
                for i, command in enumerate(code):
                    if i == 32:
                        self.assertEqual(state, bank.encode(1-y, 0))
                        state ^= edit
                    if i == 64:
                        self.assertEqual(state, bank.encode((1-y) ^ edit, (1-y) ^ edit))
                    state = wheel.transition(state, command)
                self.assertEqual(state, (1-y) ^ edit)


if __name__ == "__main__":
    unittest.main()
