import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_seek as seek


class SelectedPacketTests(unittest.TestCase):
    def test_next_target(self):
        for d in (13, 14, 45, 46):
            for bits in product((0, 1), repeat=4):
                self.assertEqual(seek.single(d, *bits, "python"), "python")

    def test_all_first_packets(self):
        for d in (61, 62):
            for x, y in product((0, 1), repeat=2):
                for p in seek.pipe.PACKETS:
                    name, result = seek.replay(d, x, y, (p,), "python")
                    u, a, b, c = p
                    self.assertEqual(name, "python")
                    self.assertEqual(result, [x ^ y, c ^ ((u | (x ^ y)) & (a == b))])

    def test_unaligned_address(self):
        with self.assertRaises(ValueError):
            seek.replay(60, 0, 0, ((0, 1, 0, 1),), "python")


if __name__ == "__main__":
    unittest.main()
