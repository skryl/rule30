import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_orbit as orbit


class OrbitTests(unittest.TestCase):
    def test_causal_strip(self):
        name, bits, checks = orbit.phase(1, 3, 2, 4, "111", "python")
        self.assertEqual((name, bits, checks), ("python", "0000001100111", 15))

    def test_blocked(self):
        self.assertEqual(orbit.blocked("10", 1, 2, "python")[:2], ("python", 8))

    def test_long(self):
        with self.assertRaises(ValueError):
            orbit.blocked("000", 1, 1, "python")


if __name__ == "__main__":
    unittest.main()
