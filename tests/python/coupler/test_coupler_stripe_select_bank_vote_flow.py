import unittest
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_flow import (
    encode, replay, timing,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteFlowTests(unittest.TestCase):
    def test_timing_words(self):
        patches = set()
        for letters in product("IW", repeat=3):
            word = "".join(letters)
            bits = encode(word)
            self.assertEqual(timing(bits, 3)[0], word)
            patches.add(bits)
        self.assertEqual(len(patches), 8)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the physical trials")
    def test_truth_table(self):
        cases = set()
        for raw in ("00", "01", "10", "11"):
            _, _, gates = replay(raw, 8)
            g = gates[0]
            self.assertEqual(g.new, g.target ^ g.source)
            cases.add((g.target, g.source))
        self.assertEqual(cases, set(product(range(2), repeat=2)))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trace")
    def test_steering(self):
        word = "IWWWIIIIWIIWWIII"
        bits = encode(word)
        _, choices, gates = replay(bits, 256)
        self.assertTrue(choices.startswith(word))
        self.assertTrue(any(g.wait for g in gates[len(word)+1:]))
        _, other, changed = replay(bits[:-1]+str(1-int(bits[-1])), 256)
        n = len(word)
        self.assertEqual(other[:n-1], choices[:n-1])
        self.assertNotEqual(other[n-1], choices[n-1])
        self.assertEqual(gates[n-1].tick, changed[n-1].tick)
