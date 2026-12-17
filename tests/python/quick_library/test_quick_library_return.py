from itertools import product
import unittest

from research.quick_library.study_return import quick_library_return as carrier


class AddressReturn(unittest.TestCase):
    def test_transitions(self):
        carrier.validate()

    def test_separation(self):
        steps = 12
        origin = 7*steps
        first, _, wake = carrier.request("10", steps, 0, "101000")
        other, _, _ = carrier.request("11", steps, 0, "101000")
        changed, _, _ = carrier.request("10", steps, 1, "101000")
        self.assertEqual(first.start, changed.start)
        self.assertEqual([first.start+j for j, (x, y) in enumerate(zip(first.data, changed.data))
                          if x != y], [origin+23])
        self.assertTrue(any(first[i] != other[i] for i in range(first.start, 1)))
        self.assertTrue(all(first[i] == other[i] for i in range(1, origin+75)))
        self.assertEqual([first[i] for i in range(origin-wake+1, origin+1)],
                         [int("0010011"[i % 7]) for i in range(origin-wake+1, origin+1)])

    def test_nand(self):
        for v, b in product((0, 1), repeat=2):
            for change in (None, 0):
                result = carrier.replay(str(b), 1, v, "111011", change=change)
                k = v ^ int(change is not None)
                self.assertEqual(result[2], [v, 1-(k & b)])

    def test_round_trip(self):
        for count, v, ops in [(0, 1, "1"), (8, 0, "10"), (17, 1, "010110")]:
            _, start, observed = carrier.replay(ops, count, v, "0010100")
            reference = carrier.replay(ops, count, v, "0010100", backend="python")
            self.assertEqual(observed, reference[2])
            self.assertEqual(start+90*count, 41+98*count)
            self.assertEqual(len(observed), count+1)

    def test_latch(self):
        unedited = carrier.replay("1", 10, 0)[2]
        for j in (0, 4, 9):
            alt = carrier.replay("1", 10, 0, change=j)[2]
            self.assertEqual(alt, [v ^ int(k > j) for k, v in enumerate(unedited)])
        self.assertEqual(carrier.replay("0", 10, 1, change=2)[2], [1]*11)

    def test_fixed_alarm(self):
        for steps in (0, 1, 2, 3, 8):
            first = carrier.monitor_seed(steps, 0, "011")
            other = carrier.monitor_seed(steps, 1, "011")
            self.assertEqual((first.left, first.right), ("10", "0"))
            self.assertEqual(first.start, other.start)
            self.assertEqual([first.start+j for j, (x, y) in enumerate(zip(first.data, other.data))
                              if x != y], [7*steps+22])
            self.assertEqual(len(first.data), 361+547*steps+475+28+3)
            for v in (0, 1):
                _, hit = carrier.monitor(steps, v, "011")
                self.assertEqual(hit, (78+90*steps, v ^ ((steps+1)%2)))
        self.assertEqual(carrier.monitor(3, 0, "101", backend="python")[1], (348, 0))

    def test_errors(self):
        self.assertRaises(ValueError, carrier.monitor_seed, -1, 0)
        self.assertRaises(ValueError, carrier.monitor_seed, 1, 2)
        self.assertRaises(ValueError, carrier.monitor, 1, 0, extra=-1)
        self.assertRaises(ValueError, carrier.request, "", 2)
        self.assertRaises(ValueError, carrier.request, "1", -1)
        self.assertRaises(ValueError, carrier.request, "010", 10, wait=0)
        self.assertRaises(ValueError, carrier.replay, "0", 4, change=4)
