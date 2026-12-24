import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot as slot


class AddressTests(unittest.TestCase):
    def test_generated(self):
        _, data = slot.reads("", 5, backend="python")
        self.assertEqual([d for d, _ in data], [None, 7, 8, 7, 10])

    def test_held(self):
        _, data = slot.reads("00000001", 5, backend="python")
        self.assertEqual(data[0], (8, 1))
        self.assertEqual(data[2][0], 9)
        self.assertEqual(data[4], data[0])

    def test_xor(self):
        name, rows = slot.routes(4, "python")
        self.assertEqual(name, "python")
        self.assertEqual(sum(cap for _, cap, _ in rows), 4)


if __name__ == "__main__":
    unittest.main()
