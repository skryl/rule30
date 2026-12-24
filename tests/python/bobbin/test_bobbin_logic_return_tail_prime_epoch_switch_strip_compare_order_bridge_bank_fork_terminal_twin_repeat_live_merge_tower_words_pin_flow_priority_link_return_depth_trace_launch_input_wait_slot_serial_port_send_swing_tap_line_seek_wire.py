import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_seek_wire as wire


class WireTests(unittest.TestCase):
    def test_both_addresses(self):
        for k in (0, 1, 2, 5):
            for bits in product((0, 1), repeat=5):
                name, d, _ = wire.replay(k, *bits, tail=(1, 1, 0, 1), backend="python")
                self.assertEqual(name, "python")
                self.assertEqual(d, 8 if bits[0] else 16*k+14)

    def test_single_enable(self):
        for k in (0, 6, 240):
            a, b = [wire.board(k, e, 1, 0, (0, 1)) for e in (0, 1)]
            self.assertEqual([a.start+i for i, (x, y) in
                              enumerate(zip(a.data, b.data)) if x != y], [-56])

    def test_both_results_used(self):
        for e, y in product((0, 1), repeat=2):
            _, _, actual = wire.replay(3, e, 1, y, 0, 1, backend="python")
            self.assertEqual(actual, (1-y, e, 1, y & (1-e)))


if __name__ == "__main__":
    unittest.main()
