import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_dual as dual


class IndependentXorTests(unittest.TestCase):
    def test_two_literal_inputs(self):
        for u, v in product((0, 1), repeat=2):
            for first in dual.pipe.PACKETS:
                row = dual.board(u, v, first)
                name, rows = dual.tap.sample(row, dual.tap.probes(0), "python")
                self.assertEqual(name, "python")
                self.assertEqual(dual.tap.scan(rows)[1], (6, u, v, u ^ v))

    def test_position(self):
        raw = dual.pipe.codes(dual.pipe.PACKETS)[0]
        x, y = [dual.board(u, u, raw) for u in (0, 1)]
        self.assertEqual([x.start+i for i, (a, b) in
                          enumerate(zip(x.data, y.data)) if a != b], [-56, -55])

    def test_bad_size(self):
        with self.assertRaises(ValueError):
            dual.replay(1, 0, (1, 0))


if __name__ == "__main__":
    unittest.main()
