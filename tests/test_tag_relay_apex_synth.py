import random
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.synth import tag_relay_apex_synth as s


class ApexSynthesis(unittest.TestCase):
    def test_transpositions(self):
        for a in range(16):
            for b in range(16):
                w = s.exchange(a, b)
                self.assertEqual(len(w), 12)
                self.assertLessEqual(sum(w), 85)
                self.assertEqual(sum(w) % 2, int(a != b))
                for i in range(16):
                    self.assertEqual(s.action(w, i), b if i == a else a if i == b else i)

    def test_padding(self):
        for budget in range(90, 124, 2):
            w = s.fill(budget)
            self.assertEqual((len(w), sum(w)), (24, budget))
            self.assertEqual([s.action(w, i) for i in range(16)], list(range(16)))

    def test_permutation_parity(self):
        rng = random.Random(2518)
        for _ in range(120):
            table = rng.sample(range(16), 16)
            odd = sum(table[i] > table[j] for j in range(16) for i in range(j)) % 2
            w = s.compile(table)
            self.assertEqual((len(w), sum(w)), (204, 1366+odd))
            self.assertEqual(s.duration(w), 3522644+86*odd)
            self.assertEqual([s.action(w, i) for i in range(16)], table)

    def test_domain(self):
        with self.assertRaises(ValueError):
            s.compile([0]*16)
        with self.assertRaises(ValueError):
            s.exchange(16, 3)
        with self.assertRaises(ValueError):
            s.fill(101)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_raw_exchange(self):
        w = s.exchange(0, 1)
        _, ticks, labels = s.primary.replay(0, w, "01101"*5, left="101", right="0111")
        self.assertEqual(ticks, 206066)
        self.assertEqual(labels, (0, 0, 2, 12, 3, 10, 10, 11, 7, 3, 15, 10, 1))


if __name__ == "__main__":
    unittest.main()
