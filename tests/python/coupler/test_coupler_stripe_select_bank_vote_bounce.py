import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_bounce import (
    antecedent, replay, shuttle, trials,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteBounceTests(unittest.TestCase):
    def test_reflections(self):
        marks = range(12, 101, 12)
        starts, turns = shuttle(marks, 100)
        self.assertEqual(starts, [12, 24, 48, 96])
        self.assertEqual(turns, [(15, 6), (30, 12), (60, 24)])
        self.assertEqual(shuttle([12, 36, 48, 96], 100)[0], [12])

    def test_antecedent(self):
        target = "101111000110000000001011111"
        for t in (0, 1, 2, 3, 32, 384):
            bits = antecedent(target, t)
            for _ in range(t):
                row = bits + "00"
                bits = "".join(str(int(row[i]) ^ int("1" in row[i+1:i+3]))
                               for i in range(len(bits)))
            self.assertEqual(bits, target)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_base(self):
        _, reports, turns = replay()
        self.assertEqual([e.launch for e in reports], [131072, 262144])
        self.assertEqual([e.depth for e in reports], [17, 19])
        self.assertEqual(turns, [(163840, 65536), (327680, 131072)])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_inputs(self):
        cases = trials()
        self.assertEqual(len(cases), 8)
        self.assertEqual(sum(b.kind == "skip" for a, b in cases.values()), 2)
        self.assertEqual({b.depth for a, b in cases.values()}, {19, 21, 23})
