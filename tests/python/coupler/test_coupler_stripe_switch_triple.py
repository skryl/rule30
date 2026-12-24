import unittest
from itertools import product

from research.coupler.stripe_switch.coupler_stripe_switch_triple import (
    PINS, PORTS, UPPER, decode, inspect, seed,
)
from research.general.orbits.orbits import EXE


class TripleTests(unittest.TestCase):
    def test_literal_positions(self):
        empty = seed([0]*6)
        self.assertEqual(int(empty.data[::-1], 2), 0x3ff0496b2217fea086434c2fdde3c59d400ff5a811c76)
        for bits in product((0, 1), repeat=6):
            row = seed(bits)
            self.assertEqual(tuple(row[i] for i in PINS), bits)
            self.assertTrue(all(row[j] == empty[j] for j in range(-850, 320) if j not in PINS))

    def test_all_assignments(self):
        outcomes = {}
        for bits in product((0, 1), repeat=6):
            report = inspect(bits, "python")[1:]
            state, operands, actions = report
            self.assertEqual(set(operands), {0, 1})
            self.assertEqual({action[1] for action in actions}, {0, 1})
            self.assertEqual(outcomes.setdefault(state, report), report)
        self.assertEqual(len(outcomes), 4)
        self.assertEqual(len({data[2] for data in outcomes.values()}), 4)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for a second replay")
    def test_native(self):
        for state in range(4):
            bits = tuple(int(k == 2*state) for k in range(6))
            self.assertEqual(inspect(bits)[1:], inspect(bits, "python")[1:])

    def test_remote_phases(self):
        # Representative upper targets from the optional --upper replay.
        words = ("1101000000101110000001000010", "1010000001001011111001011001",
                 "1011000011010011100110101111", "1110011100111110110001100010")
        for i, word in enumerate(words):
            rotated = word[11:]+word[:11]
            changes = "".join(str(int(a != b)) for a, b in zip(rotated, rotated[1:]+rotated[:1]))
            self.assertEqual(decode(rotated), (i, UPPER[i]-PORTS[i]))
            self.assertEqual(decode(changes, True), decode(rotated))
