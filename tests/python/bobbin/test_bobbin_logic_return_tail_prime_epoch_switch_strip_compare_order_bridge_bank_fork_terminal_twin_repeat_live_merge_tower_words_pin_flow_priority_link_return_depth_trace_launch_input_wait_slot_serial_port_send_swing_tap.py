import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_tap as tap


class LiveReadTests(unittest.TestCase):
    def test_first_markers(self):
        for w, k, b, u, x in product((0, 1), repeat=5):
            for d in (1, 2, 3, 4, 17, 58):
                bits = "0"*(d-1)+"1"+str(u)+str(x)+"101"
                c = int(bits[0])
                a, r = tap.initial(w, k, b, c, bits[1:])
                self.assertEqual(a, (w, k, b, c))
                self.assertEqual(r[:3], (d, u, x))
                if b:
                    self.assertEqual(r[3], x ^ u)

    def test_one_pin(self):
        a, b = tap.board(0, 0, 1, 0), tap.board(0, 0, 1, 1)
        self.assertEqual(a.start, -49)
        self.assertEqual(a.data[1:], b.data[1:])
        self.assertEqual(a.data[0]+b.data[0], "01")

    def test_bounds(self):
        with self.assertRaises(ValueError):
            tap.board(0, 0, 1, 0, "21")
        with self.assertRaises(ValueError):
            tap.initial(0, 1, 1, 0, "")


if __name__ == "__main__":
    unittest.main()
