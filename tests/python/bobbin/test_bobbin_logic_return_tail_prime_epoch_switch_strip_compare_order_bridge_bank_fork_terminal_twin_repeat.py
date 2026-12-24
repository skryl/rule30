import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat as run


class ReloadTests(unittest.TestCase):
    def test_every_three_contacts(self):
        for commands in product(".01", repeat=3):
            for q in range(2):
                state = q
                expected = []
                for command in commands:
                    if command != ".":
                        state = int(command)
                    expected.append(state)
                _, readings = run.contact("".join(commands), q, backend="python")
                self.assertEqual(readings, expected)

    def test_program_independence(self):
        west, east = run.source("1.0.", 64)
        code = run.inverse(west, east)
        self.assertEqual(len(code), 512)
        for c in (".", "0", "1"):
            a, b = run.source("1.0."+c, 64)
            self.assertTrue(run.inverse(a, b).endswith(code))

    def test_malformed(self):
        for cmd, slot in [("", 32), ("?", 64), ("1", 16), (".0", 34)]:
            with self.assertRaises(ValueError):
                run.source(cmd, slot)


if __name__ == "__main__":
    unittest.main()
