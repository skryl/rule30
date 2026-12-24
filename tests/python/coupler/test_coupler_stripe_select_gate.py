import unittest
from itertools import product
from research.coupler.stripe_select.coupler_stripe_select_gate import (
    Combine, Put, prepare, raw, replay,
)
from research.general.orbits.orbits import EXE


class StripeGateTests(unittest.TestCase):
    def test_same_receiver(self):
        for table in range(16):
            wires, walls, outputs = set(), set(), []
            for c, p in product(range(2), repeat=2):
                _, tape, frames = raw(table, c, p, tail="10101111", backend="python")
                self.assertEqual(len(tape), 128)
                wires.add(tape)
                walls.add(frames[:4])
                outputs.append(int(frames[4][0]))
            self.assertEqual(len(wires), 1)
            self.assertEqual(len(walls), 1)
            self.assertEqual(sum(bit << k for k, bit in enumerate(outputs)), table)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for all 64 gate and write combinations")
    def test_physical_writes(self):
        for table, c, p in product(range(16), range(2), range(2)):
            program = [Combine(Put(p, 1-c), table), Put(0, 0)]
            _, t, (source, decision, target) = replay(program, 0)
            self.assertEqual(t, 196)
            self.assertEqual((int(source[0]), int(source[2])), (c, p))
            result = (table >> (2*c+p)) & 1
            self.assertEqual(decision, f"{result}1")
            self.assertEqual(target, ("1100011", "1111000")[result])

    def test_composed(self):
        program = [Put(0, 1), Combine(Put(0, 1, 0, 128), 6, 256),
                   Combine(Put(1, 0), 8), Put(1, 1, 0)]
        self.assertEqual(len(prepare(program)), 1+2*640)
        for b in (0, 1):
            _, t, v = replay(program, b, backend="python", tail="010001")
            self.assertEqual(t, 648)
            self.assertEqual(replay(program, b)[2], v)

    def test_invalid(self):
        for n, d in [(-1, 64), (16, 64), (1, 63), (1, 0)]:
            with self.assertRaises(ValueError):
                raw(n, 0, 0, d)
        with self.assertRaises(ValueError):
            replay([], 0)
