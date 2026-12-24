import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial as serial


class SerialTests(unittest.TestCase):
    def test_missing(self):
        name, events, alarms = serial.replay("1", 16390, backend="python")
        self.assertEqual(name, "python")
        self.assertEqual(events, [(8193, 1), (16385, 1)])
        self.assertEqual(alarms, [16385])

    def test_equal_tick_different_sides(self):
        _, events, alarms = serial.replay("", 16390, backend="python")
        self.assertEqual(events, [(8196, 7), (16388, 8)])
        self.assertEqual(alarms, [])

    def test_one_cell(self):
        answer = serial.separation(9, 2, "python")
        self.assertEqual(answer, ("python", (8, 0), (8, 1), 10, 9, [65541]))

    def test_camera(self):
        with self.assertRaises(ValueError):
            serial.replay("", 8200, 2, "python")


if __name__ == "__main__":
    unittest.main()
