import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_pipe as pipe


class PacketSweepTests(unittest.TestCase):
    def test_packet_pairs(self):
        for a, b in product(pipe.PACKETS, repeat=2):
            self.assertEqual(pipe.recover(a, pipe.write(a, b)), b)
            for e in (0, 1):
                pipe.replay(e, (a, b), 4, "python")

    def test_single_pin_and_counter(self):
        p = pipe.PACKETS
        a, b = pipe.board(0, p), pipe.board(1, p)
        self.assertEqual([a.start+i for i, (x, y) in
                          enumerate(zip(a.data, b.data)) if x != y], [-29])
        for e in (0, 1):
            name, values = pipe.counter(e, p, 20, "python")
            self.assertEqual(name, "python")
            self.assertEqual(values, [(i*e) % 4 for i in range(20)])

    def test_short_packet(self):
        with self.assertRaises(ValueError):
            pipe.board(1, [(0, 1, 1)])


if __name__ == "__main__":
    unittest.main()
