import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_dual_feed as feed


class ComparisonStreamTests(unittest.TestCase):
    def test_all_inputs(self):
        for pins in product((0, 1), repeat=4):
            _, e, x, y = pins
            name, outputs = feed.replay(*pins, 64, "python")
            self.assertEqual(name, "python")
            self.assertEqual(outputs[::2], [e & x & y]*33)
            self.assertEqual(outputs[1::2], [y & (1-(e & x))]*32)

    def test_first_marker(self):
        for pins in product((0, 1), repeat=4):
            u, e, _, _ = pins
            row = feed.board(*pins)
            _, data = feed.tap.sample(row, feed.tap.probes(0), "python")
            self.assertEqual(feed.tap.scan(data)[1][0], 7 if u else (8 if e else 14))

    def test_only_enable_changes(self):
        for u, x, y in product((0, 1), repeat=3):
            a, b = [feed.board(u, e, x, y) for e in (0, 1)]
            self.assertEqual(a.start, -64)
            self.assertEqual([a.start+i for i, (l, r) in
                              enumerate(zip(a.data, b.data)) if l != r], [-56])


if __name__ == "__main__":
    unittest.main()
