import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.conjoin_half.tag_relay_apex_conjoin_half import (
    AGAIN, PAIR, PAIRS, RESULTS, WORDS, certificates, changes, replay, tick,
)


class Half(unittest.TestCase):
    def test_both_cuts(self):
        for i in range(3):
            paths = [certificates(i, d) for d in range(3)]
            self.assertEqual(len({p for p, _ in paths}), 1)
            self.assertTrue(all(p > 0 and q > 0 for p, q in paths))
            self.assertEqual(changes(i, i), ())
        self.assertEqual(changes(1, 0), (PAIR,))
        self.assertEqual(changes(2, 0), ((PAIR[0], 77),))
        self.assertEqual(changes(0, 2), ((AGAIN[0], 76),))

    def test_sum_writes(self):
        for pair in PAIRS:
            a, b = map(int, pair)
            i = a+b
            q = "010"+pair[0]+"0000"+pair[1]
            for n in range(17):
                q = tick(q, n)
            self.assertEqual(q, WORDS[i])
            r = tick(q, 17)
            self.assertEqual(q[0]+r[0], RESULTS[i])
            self.assertEqual(r, q[1:]+("01000" if a ^ b else ""))
            self.assertEqual(tick(r, 18), r[1:]+("0" if a & b else ""))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_second_pulse(self):
        hit = replay("01", 2, right="11010", future="011011001000101")
        self.assertEqual(hit.flips, (PAIR, (AGAIN[0], PAIR[1])))
        self.assertEqual((hit.initial, hit.second, hit.heads, hit.empty), ("10", "01", "01", "1"))
        self.assertEqual(hit.queues, ("0100", "100", "000"))


if __name__ == "__main__":
    unittest.main()
