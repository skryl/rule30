import unittest
from itertools import product

from research.bobbin.station.flight import check
from research.bobbin.station.bobbin_station import (
    GATES, WATCH, inverse, program, run, west,
)
from research.quad.command.quad_command import (
    COMMANDS, program as reference, signature,
)
from research.quad.station.quad_station import bits, inverse as serial


class StationTests(unittest.TestCase):
    def test_parallel_inverse(self):
        for n in range(1, 8):
            for x, c, r in product(range(1 << n), range(2), range(2)):
                self.assertEqual(bits(inverse(x, n, c, r), n),
                                 serial(bits(x, n), c, r))

    def test_program_prefix(self):
        for ops in (tuple(COMMANDS), program(2)[:10], program(2)[-8:]):
            self.assertEqual(west(ops), reference(ops, len(ops)-1))
        self.assertEqual([i for i, op in enumerate(program(13)) if op == "erase"], [301])
        self.assertEqual(WATCH, signature("erase", 0))

    def test_finite_crossing(self):
        for p, q in product((0, 1), repeat=2):
            self.assertEqual(check(p, q), (p, q, 1-p*q, p*q))
            self.assertEqual(check(p, q, storage=True), (1, 1, 1-p*q, p*q))

    def test_inputs_and_diagnostics(self):
        with self.assertRaises(ValueError):
            run(0, 1, edit=True)
        with self.assertRaises(ValueError):
            run(1, 1, edit=True, slots=(0, 0))
        with self.assertRaises(ValueError):
            run(1, 1, -1)
        for p, q in product((0, 1), repeat=2):
            trace = run(p, q)
            values = [p, q]
            for i, j in GATES:
                values.append(1 - values[i]*values[j])
            self.assertEqual(trace.samples, tuple(values))
            self.assertEqual(trace.reloads, tuple(values[2:6]))
            self.assertEqual(trace.fires, (78336,) if p*q else ())
            self.assertEqual(trace.last_tick, 79152)
            changed = run(1, 1, slots=(p, q))
            self.assertEqual(changed.samples[2], 1-p*q)
            self.assertEqual(changed.fires, trace.fires)
        edited = run(1, 1, edit=True)
        self.assertEqual(edited.reloads, (1, 0, 1, 0))
        self.assertFalse(edited.fires)


if __name__ == "__main__":
    unittest.main()
