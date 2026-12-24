import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port as port


class PortTests(unittest.TestCase):
    def test_odd(self):
        name, c, old, release, new, _ = port.action("000000001", 8, 9, "python")
        self.assertEqual((name, c, release, new), ("python", 0, 1, old[0]))

    def test_even(self):
        name, c, old, release, new, _ = port.action("", 4, 8, "python")
        self.assertEqual((name, c, release, new), ("python", 1, 3, 1-old[0]))

    def test_no_record(self):
        with self.assertRaises(AssertionError):
            port.action("", 3, 7, "python")


if __name__ == "__main__":
    unittest.main()
