import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_span as span


class AlternatingGateTests(unittest.TestCase):
    def test_local_chain(self):
        for bits in product((0, 1), repeat=4):
            for d in (5, 9, 17):
                row = span.board(d, bits)
                windows = [span.gate(2*j, d) for j in range((d-1)//4+1)]
                _, raw = span.tap.sample(row, windows, "python")
                states = [span.read(x) for x in raw]
                self.assertEqual(states[0], bits)
                for x, y in zip(states, states[1:]):
                    span.check(x, y)

    def test_western_address(self):
        for d in (5, 8, 20):
            row = span.board(d, (1, 0, 0, 1))
            self.assertEqual(row.start, -48-d-3)

    def test_reject_short_gap(self):
        with self.assertRaises(ValueError):
            span.board(4, (0, 1, 0, 1))


if __name__ == "__main__":
    unittest.main()
