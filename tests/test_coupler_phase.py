import unittest

from research.coupler.afterimage.coupler_afterimage import install
from research.coupler.badge.coupler_badge import tag
from research.coupler.seal.coupler_seal import raw
from research.general.orbits.orbits import sample


class PhaseTests(unittest.TestCase):
    def test_vertical(self):
        for word, age in (("", 0), ("10", 7), ("110", 9)):
            packet = raw("0")+tag(word)[::-1]
            x = install(packet, age)
            tip = 40*age+len(packet)+21
            width = 80
            _, states = sample(x, [(t, tip+t+1-width, width)
                                   for t in (0, 1, 2, 4, 8, 16, 32)], "auto")
            _, values = sample(x, [(r, tip, 65) for r in range(65+width)], "auto")
            columns = ["".join(values[t+i][t] for i in range(width)) for t in range(65)]
            for k, row in enumerate(states[1:]):
                d = next(i for i, (a, b) in enumerate(zip(states[0][::-1], row[::-1]))
                         if a != b)
                for t in range(65-2**k):
                    self.assertEqual(columns[t][:d], columns[t+2**k][:d])
                    self.assertNotEqual(columns[t][d], columns[t+2**k][d])
                for t, col in enumerate(columns):
                    for r in range(65):
                        self.assertEqual(col[:d+1] == columns[r][:d+1],
                                         (t-r) % (2**(k+1)) == 0)
