import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_seek_wire_relay as relay


class ConditionalRelayTests(unittest.TestCase):
    def test_gate_inputs(self):
        for bits in product((0, 1), repeat=5):
            e, x, y, c, a = bits
            name, d, trace = relay.replay(*bits, backend="python")
            self.assertEqual((name, d), ("python", 1022))
            self.assertEqual(trace, [a ^ (e & x & (y == c))])

    def test_first_packet(self):
        for enable in (0, 1):
            p = ((0, 1, 1, 1),)
            name, d, trace = relay.replay(enable, 1, 1, 1, 0, p, backend="python")
            self.assertEqual((name, d, trace), ("python", 16382, [enable, 1-enable]))

    def test_single_input_difference(self):
        for h in (0, 15):
            a, b = [relay.board(h, e, 1, 0, 1, 0, ()) for e in (0, 1)]
            self.assertEqual([a.start+i for i, (x, y) in
                              enumerate(zip(a.data, b.data)) if x != y], [-56])


if __name__ == "__main__":
    unittest.main()
