import unittest

from research.bobbin.relay import bobbin_relay_rail_twenty_three_field_lift as lift
from research.bobbin.relay.bobbin_relay_rail_twenty_three_logic_flow_aligned import (
    selector, unscan,
)


class LiftTest(unittest.TestCase):
    def test_read_and_reconstruct(self):
        self.assertEqual(lift.verify(), dict(blocked=110, witness=3212,
                                             back=356, rank=489, front=168))

    def test_timing(self):
        # An A plate commutes through a full train. The aligned zero
        # detector passes a single pulse but fails on the second pulse.
        passive = f"{0x3e28:014b}"[::-1]
        for k in (1, 2, 9):
            train = lift.Q*k
            self.assertEqual(unscan(train, passive), (train, passive))
            for bits in (passive, selector()):
                current = train
                for bit in bits:
                    current = lift.advance(current, int(bit))
                self.assertEqual(unscan(train, bits)[0], current)
        self.assertEqual(unscan(lift.Q, selector())[0], lift.Q)
        self.assertNotEqual(unscan(lift.Q*2, selector())[0], lift.Q*2)

    def test_finite_radius(self):
        _, edges, back, front, radius = lift.closure(22, finite=True)
        self.assertEqual((len(edges), len(back), len(front)), (2797, 1969, 168))
        self.assertEqual(2*radius+1, 69)
        self.assertTrue(all(w[:10] == w[12:] for w in front))
        self.assertEqual(lift.trim(edges), (back, radius))

    def test_masked_predecessors(self):
        pulse = lift.Q*2
        for bit in (0, 1):
            output = lift.advance(pulse, bit)
            self.assertIn(pulse[:-1], lift.predecessors(output))


if __name__ == "__main__":
    unittest.main()
