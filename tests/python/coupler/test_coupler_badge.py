import itertools
import unittest

from research.coupler.badge.coupler_badge import accepts, phases, tag
from research.coupler.seal.coupler_seal import raw, trace


def words(k):
    return ["".join(x) for i in range(k+1) for x in itertools.product("01", repeat=i)]


class BadgeTests(unittest.TestCase):
    def test_disjoint(self):
        labels = words(3)
        for j, u in enumerate(labels):
            self.assertEqual(len(tag(u)), 6*len(u)+4)
            mask = (1 << (6*len(u)+5))-1
            for v in labels[j+1:]:
                self.assertTrue(phases(u).isdisjoint(x & mask for x in phases(v)))

    def test_transmission(self):
        labels = words(2)
        for u in labels:
            packet = raw("0110")+tag(u)[::-1]
            for age, wake in itertools.product((0, 7, 30), (0, 1, 13, 42)):
                samples = trace(packet, age, wake, 17)
                self.assertEqual(samples.index("1"), wake)
                self.assertEqual([w for w in labels if accepts(w, samples[wake:])], [u])

    def test_short(self):
        with self.assertRaises(ValueError):
            accepts("1", "1"*10)
