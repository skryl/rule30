import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap_line as line


class RoutedAnswerTests(unittest.TestCase):
    def test_literal_family(self):
        rows = [line.prepare(*pins) for pins in product((0, 1), repeat=3)]
        self.assertEqual(len({r.data[3:] for r in rows}), 1)
        self.assertEqual(len({r.data[:3] for r in rows}), 8)
        for row in rows:
            self.assertEqual(row.start, -48-line.DEPTH-3)

    def test_two_outputs(self):
        for d in (1, 2, 3, 4, 5, 6, 13):
            seen = set()
            for u, x, y in product((0, 1), repeat=3):
                bits = "0"*(d-1)+"1"+str(u)+str(x)+str(y)
                row = line.tap.board(0, 0, 1, int(bits[0]), bits[1:])
                _, rows = line.tap.sample(row, line.tap.probes(0), "python")
                depth, command, result, data = line.decode(rows)
                self.assertEqual(depth, d)
                self.assertEqual(result, x ^ u)
                self.assertEqual(data[d:d+3], (u, x, y))
                seen.add((command, result, y))
            self.assertEqual(len(seen), 8)

    def test_range(self):
        with self.assertRaises(ValueError):
            line.prepare(0, 0, 1, 0)


if __name__ == "__main__":
    unittest.main()
