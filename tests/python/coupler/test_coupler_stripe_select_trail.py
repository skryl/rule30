import unittest
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select import block, word
from research.coupler.stripe_select.coupler_stripe_select_trail import replay, reset
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


class StripeTrailTests(unittest.TestCase):
    def test_only_five_cells(self):
        for d, b, p, z in product((64, 128, 320), range(2), range(2), (0, 1, 9, 16, 31)):
            tape = word(block((1, 0)), 2*d)+f"{b}1{p}{p}0"+word(z, 5)
            _, (packet,) = sample(Row(tape), [(d, d+7, 3)], "python")
            self.assertEqual(packet, f"{b&(1-p)}{1-p}{b}")

    def test_one_cell_recall(self):
        for p, f, a in product(range(2), repeat=3):
            program = reset(2, p, f, a)
            left, right = (replay(program, b, "python")[1] for b in (0, 1))
            self.assertEqual(left[-2][1][0], right[-2][1][0])
            self.assertNotEqual(left[-2][1][2], right[-2][1][2])
            self.assertEqual(left[-1][1][:7], right[-1][1][:7])
            self.assertEqual((left[-1][2][2], right[-1][2][2]), ("0", "1"))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the complete two-write check")
    def test_all_programs(self):
        for p, q, f, u, v, g, b in product(range(2), repeat=7):
            program = [(64, p, q, f), (64, u, v, g)]
            _, (_, (t, raw, mixed)) = replay(program, b, tail="1101010010")
            self.assertEqual(t, 128)
            self.assertEqual(int(raw[8]), 1 ^ p ^ b)
            self.assertEqual(int(mixed[2]), int(raw[6]) ^ int(raw[8]))

    def test_mixed_delays(self):
        p = [(128, 0, 1, 1), (64, 1, 1, 0), (192, 1, 0, 0), (320, 0, 1, 1)]
        for b in (0, 1):
            self.assertEqual(replay(p, b, "python")[1], replay(p, b)[1])
        with self.assertRaises(ValueError):
            reset(-1)
        with self.assertRaises(ValueError):
            replay(p[:1], 0)
