import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line_dual_segment as segment


class LiteralChainTests(unittest.TestCase):
    def test_common_continuation(self):
        rest = ((0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 0, 0))
        self.assertEqual(segment.verify(rest, "python"), "python")

    def test_local_change(self):
        reference = None
        for record in segment.pipe.PACKETS:
            row, stages = segment.prepare(0, 1, (record, *segment.pipe.PACKETS))
            first = stages[0][:32]
            self.assertEqual(first[:8], (0, 0, 0, 0)+record)
            self.assertEqual(sum(v << i for i, v in enumerate(first[24:])), 0x61)
            if reference is None:
                reference = row
            for i, (x, y) in enumerate(zip(reference.data, row.data)):
                if x != y:
                    self.assertIn(row.start+i, range(-80, -60))

    def test_first_answer_ignores_corrections(self):
        for record in segment.pipe.PACKETS:
            for e in (0, 1):
                raw = "000000"+str(e)+"0000"+"".join(map(str, record))
                row = segment.tap.board(0, 0, 1, 0, raw)
                _, samples = segment.tap.sample(row, [(4, -60, 1)], "python")
                self.assertEqual(int(samples[0]), segment.update(e, record))


if __name__ == "__main__":
    unittest.main()
