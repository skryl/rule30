"""Three independent sites on a common Rule 30 trajectory."""
import unittest
from itertools import product

from research.general.lamp_courier import lamp_courier as courier


class TestCourier(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.results = courier.tree("python")
        cls.by_flips = {(v.bits[0], v.flips): v for v in cls.results}

    def test_tree(self):
        self.assertEqual(len(self.results), 16)
        self.assertEqual(len(self.by_flips), 16)
        self.assertEqual({v.bits for v in self.results}, set(product((0, 1), repeat=4)))
        self.assertEqual(courier.WRITES, ((21, 25), (535, 331), (7712, 4514)))
        for t, _, j in courier.FLIGHTS:
            self.assertGreater(j, 5+t)

    def test_untouched(self):
        a, b = (self.by_flips[x, ()] for x in (0, 1))
        self.assertEqual(a.bits, (0, 1, 0, 1))
        self.assertEqual(b.bits, (1, 0, 1, 0))
        self.assertEqual((a.previous, b.previous), ((1, 1, 0), (1, 0, 1)))
        self.assertEqual((a.received, b.received), ((1, 0, 1), (0, 1, 0)))
        self.assertEqual((a.starts, b.starts), ((25, 225, 3209), (17, 233, 3201)))
        self.assertEqual((a.report, b.report), ("111", "110"))

    def test_single_changes(self):
        for bit in (0, 1):
            real = self.by_flips[bit, ()]
            for i, key in enumerate(courier.WRITES):
                other = self.by_flips[bit, (key,)]
                self.assertEqual(other.received[:i+1], real.received[:i+1])
                self.assertEqual(other.gates[:i+1], real.gates[:i+1])
                self.assertNotEqual(other.report, real.report)
                for j in range(i+1, 3):
                    self.assertNotEqual(other.gates[j], real.gates[j])
                    self.assertEqual(abs(other.starts[j]-real.starts[j]), 8)

    def test_joint_changes(self):
        for x in self.results:
            a, b, c, d = x.bits
            self.assertEqual(x.received, (1-a, 1-b, 1-c))
            self.assertEqual(x.gates, tuple("00"+str(v) for v in (a, b, c)))
            self.assertEqual(x.starts, (25-8*a, 233-8*b, 3209-8*c))
            self.assertEqual(x.report, "11"+str(d))
            real = self.by_flips[a, ()]
            self.assertEqual(x.report != real.report, len(x.flips) % 2 == 1)

    def test_launch(self):
        data = tuple(courier.launch_checks("python"))
        self.assertEqual(len(data), 28)
        for u, v in zip(data[::2], data[1::2]):
            self.assertEqual(u[0], v[0])
            self.assertEqual(u[2], v[2])
            self.assertNotEqual(u[3], v[3])
            self.assertNotEqual(u[4], v[4])

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            courier.trial(0, 1, 2, 1, backend="python")


if __name__ == "__main__":
    unittest.main()
