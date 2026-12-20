"""The short fanout and complete generated-record comparisons."""
import unittest

from research.general.lamp_stop import records


class LampStopRecords(unittest.TestCase):
    def test_one_to_four(self):
        for u, v in (("0", "1"), ("1", "0"), ("0110", "1001"), ("1", "1")):
            self.assertTrue(records.fan(u, v))

    def test_cost_and_exterior(self):
        for age, count in ((0, 328), (1, 376), (10, 200), (54, 360), (60, 328)):
            self.assertEqual(len(records.flips("0", "1", age)), count)
            self.assertEqual(len(set(records.flips("0110", "1001", age))), 4*count)
            self.assertEqual(records.flips("010", "010", age), ())

    def test_all_time_representatives(self):
        for age in (1, 10, 54, 60):
            a = records.replace("01011", "00011", age)
            b = records.replace("00011", "01011", age)
            self.assertEqual(a.phase, 0)
            self.assertEqual(a.pulses, (20973, 20990, 21007))
            self.assertEqual(b.phase, 4)
            self.assertEqual(b.pulses, ())
            self.assertEqual(a.changes, b.changes)

    def test_mixed_subsets(self):
        for u, v in (("001", "111"), ("010", "001"), ("11", "11"), ("", "")):
            self.assertEqual(bool(records.replace(u, v).pulses), bool(v.count("0") % 2))


if __name__ == "__main__":
    unittest.main()
