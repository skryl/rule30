import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_tape as tape


class TapeTests(unittest.TestCase):
    def test_recurrence(self):
        self.assertEqual(tape.recurring(1, 1, 1, (16,), "python"), ("python", 1))

    def test_zero(self):
        for c, x, z in product((0, 1), repeat=3):
            _, bit, out = tape.guarded(c, x, z, "python")
            self.assertEqual(bit, c and not x)
            self.assertEqual(out != z, c and not x)

    def test_delay(self):
        with self.assertRaises(ValueError):
            tape.station(1, 0, 1, 5)


if __name__ == "__main__":
    unittest.main()
