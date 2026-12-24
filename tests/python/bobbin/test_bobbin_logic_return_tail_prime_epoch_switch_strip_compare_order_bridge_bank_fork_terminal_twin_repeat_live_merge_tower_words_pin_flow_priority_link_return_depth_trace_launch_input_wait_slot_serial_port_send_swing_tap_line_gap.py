import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_gap as gap


class ReadModeTests(unittest.TestCase):
    def test_one_site(self):
        off, on = gap.prepare(0, 0), gap.prepare(1, 0)
        self.assertEqual(off.start, -56)
        self.assertEqual(on.start, off.start)
        self.assertEqual([off.start+i for i, (a, b) in
                          enumerate(zip(off.data, on.data)) if a != b], [-55])
        self.assertEqual(gap.controls(off, 0), 0x1D3784D90E5D639900)

    def test_packed_frame(self):
        row = gap.prepare(0, 0)
        t = 16384
        _, raw = gap.line.tap.sample(row, [(t, t+row.start, 69)], "python")
        self.assertEqual(int(raw[0][::-1], 2), gap.controls(row, t))

    def test_independent_payload(self):
        for mode in (0, 1):
            a, b = gap.prepare(mode, 0), gap.prepare(mode, 1)
            for t in (1, 128, 8192):
                self.assertEqual(gap.controls(a, t) ^ gap.controls(b, t), 1)


if __name__ == "__main__":
    unittest.main()
