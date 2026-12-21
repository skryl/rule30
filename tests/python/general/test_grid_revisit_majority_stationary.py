import unittest

from research.general.grid_revisit import grid_revisit_majority_stationary as fixed
from research.general.orbits.orbits import EXE


class StationaryTests(unittest.TestCase):
    def test_arrival(self):
        weights = (1, 2, 4, 8)
        for i in range(1, 16):
            x = fixed.replay(weights, i, last=17)
            y = fixed.replay(weights, i, last=17, suppress=True)
            k = (i & -i).bit_length()-1
            self.assertEqual(x.arrival, 13492+fixed.scan.index(k))
            self.assertEqual(x.first(y), x.arrival)
            self.assertEqual(x.first(y, 1), x.arrival+1)
            self.assertEqual(x.first(y, 2), x.arrival+2)
            self.assertEqual(x.updates[0].delay+y.updates[0].delay, 3)
            self.assertEqual(x.updates[0].tick, x.arrival+1)

    def test_pins(self):
        w = (1, 1)
        bits = "11010110010011"
        x = fixed.replay(w, 3, bits, last=11)
        original, _, _ = fixed.install(w, 3, bits, 11)
        self.assertGreaterEqual(sum(u.pin is not None for u in x.updates), len(bits)//2)
        for j, a in enumerate(x.updates):
            if a.pin is None:
                continue
            k = a.pin
            change = bits[:k]+str(1-int(bits[k]))+bits[k+1:]
            other, _, _ = fixed.install(w, 3, change, 11)
            self.assertEqual([original.start+i for i, (u, v) in
                              enumerate(zip(original.data, other.data)) if u != v],
                             [-x.program-k])
            y = fixed.replay(w, 3, change, last=11)
            self.assertEqual(x.first(y), a.tick+a.delay)
            self.assertEqual(x.updates[:j], y.updates[:j])
            b = y.updates[j]
            self.assertEqual((a.tick, a.prior, a.delay), (b.tick, b.prior, b.delay))
            self.assertEqual((a.operand, a.result), (1-b.operand, 1-b.result))

    def test_full_memory(self):
        x = fixed.replay((1, 2), 2)
        y = fixed.replay((1, 2), 2, suppress=True)
        self.assertEqual(x.first(y), x.arrival)
        self.assertEqual(x.program-x.arrival, 96*3+2-x.offset)
        self.assertGreaterEqual(len(x.updates), 144)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the cross-check")
    def test_backends(self):
        a = fixed.replay((1,), 1, last=7)
        b = fixed.replay((1,), 1, last=7, backend="python")
        self.assertEqual(a.stationary, b.stationary)
        self.assertEqual(a.updates, b.updates)

    def test_domain(self):
        for value, last in ((0, 7), (2, 3), (4, 7)):
            with self.assertRaises(ValueError):
                fixed.replay((1, 2), value, last=last)
