import unittest
from itertools import product

from research.general.orbits.orbits import sample
from research.penta_toll_swift.wake_ruler.penta_toll_swift_wake_ruler import seed
from research.penta_toll_swift.wake_split.penta_toll_swift_wake_split import (
    Reading, adder, bit, locate, mode, prefix, west, writes,
)


GATES = tuple(f"{n:03b}" for n in range(8))


class SplitTests(unittest.TestCase):
    def test_contexts(self):
        states = set()
        for n in range(3):
            for tail in product(GATES, repeat=n):
                for a, b in product(range(2), repeat=2):
                    gates = tail+(f"{a}{b}0",)
                    total = (a ^ b) & (1-(mode(gates) & a))
                    carry = a & b
                    for record in adder(gates, 4):
                        self.assertEqual(record, Reading(record.tick, carry, carry, 0, total,
                                                         carry | total, 1-(carry | total)))
                    states.add(list(prefix(west(gates), 30, 36))[-1])
        self.assertEqual(states, {49407763, 586278675, 204764027})

    def test_raw_cones(self):
        for g in ("000", "010", "100", "110"):
            gates = ["110", "001", "011", g]
            x = seed(gates)
            windows = [(t, x.start+1-t, 30) for t in range(98)]
            _, observed = sample(x, windows, backend="python")
            self.assertEqual([int(z[::-1], 2) for z in observed], list(prefix(west(gates), 30, 97)))

    def test_sum_and_carry(self):
        for a, b in product(range(2), repeat=2):
            low = list(prefix(west([f"{a}{b}0"]), 30, 200))
            self.assertEqual(bit(low[1], 3), a ^ b)
            for t in range(2, len(low)):
                self.assertEqual(bit(low[t], 3), (a & b) ^ (t % 2))
            for r in adder([f"{a}{b}0"], 10):
                self.assertEqual(r.total+2*r.carry, a+b)

    def test_physical_taps(self):
        for n, j in enumerate([3, 8, 29, 400]):
            for g in ("000", "010", "100", "110"):
                p, index, start, trace = locate([g], n)
                self.assertEqual(index, j)
                self.assertEqual(trace >> p ^ (trace & ((1 << p)-1)), (1 << p)-1)
                self.assertLessEqual(start, 1024)

    def test_fresh_writes(self):
        for a, b in (("000", "010"), ("000", "110"), ("100", "110")):
            writes_8 = list(writes([a], [b], 3))
            self.assertTrue(writes_8)
            for _, old, x, y in writes_8:
                self.assertNotEqual(old ^ x, old ^ y)
        self.assertEqual(list(writes(["010"], ["110"], 3)),
                         [(1026, 0, 1, 0), (1030, 0, 0, 1)])

    def test_invalid(self):
        for bad in ([], ["111"], ["101", "001"]):
            with self.assertRaises(ValueError):
                west(bad)
        with self.assertRaises(ValueError):
            locate(["000"], 5)
        with self.assertRaises(ValueError):
            list(adder(["110"], 0))


if __name__ == "__main__":
    unittest.main()
