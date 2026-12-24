import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_span_sweep as sweep


class SignalSweepTests(unittest.TestCase):
    def test_controls(self):
        for packet in sweep.pipe.PACKETS:
            for enable in (0, 1):
                program = (packet,)+sweep.pipe.PACKETS
                name, answers = sweep.replay(enable, program, steps=12, backend="python")
                self.assertEqual((name, answers), ("python", []))

    def test_one_literal_difference(self):
        a, b = [sweep.load(e, sweep.pipe.PACKETS) for e in (0, 1)]
        self.assertEqual(a.start, -56-64)
        self.assertEqual([a.start+i for i, (x, y) in
                          enumerate(zip(a.data, b.data)) if x != y], [-56])

    def test_constant_width(self):
        for m in range(17):
            p = sweep.pipe.PACKETS[:m]
            raw = sweep.pipe.codes(p)[0]
            self.assertEqual(len(raw), 4*m)
            self.assertEqual(sweep.decode(raw), p)
        with self.assertRaises(ValueError):
            sweep.decode((1, 1, 1))


if __name__ == "__main__":
    unittest.main()
