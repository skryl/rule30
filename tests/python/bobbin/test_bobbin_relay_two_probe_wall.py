"""Checks on the one-marker comparison, independent of a Rule 30 orbit."""

from itertools import islice, product
import unittest

from research.bobbin.relay.bobbin_relay_two_probe_wall import (
    A, EXAMPLE, L, W, particle, shift, trace, visits,
)


class ProbeWallTests(unittest.TestCase):
    def test_example(self):
        rows = list(visits(EXAMPLE, 2))
        self.assertEqual([(i, state.pc, n) for i, _, state, n in rows],
                         [(12, 0, 10), (52, 1, 35), (822, 2, 735), (2782, 3, 1715)])
        self.assertEqual(rows[-1][1].tick, 31315724494320)

    def test_instructions(self):
        for x, y in product(range(3), repeat=2):
            n = 2**x * 3**y
            for op, label, expected in (
                (("incX", 1), 1, 70*n), (("incY", 1), 1, 105*n),
                (("decX", 1, 2), 1 if x else 2, 35*n//(2 if x else 1)),
                (("decY", 1, 2), 1 if y else 2, 35*n//(3 if y else 1)),
            ):
                program = (op, ("halt",), ("halt",))
                samples = list(visits(program, n))
                self.assertEqual(len(samples), 2)
                self.assertEqual(samples[0][3], 5*n)
                self.assertEqual(samples[1][2].pc, label)
                self.assertEqual(samples[1][3], expected)

    def test_paths(self):
        for m in range(7):
            dt, p, q = shift(m)
            self.assertLess(dt, 200_000_000_000)
            self.assertTrue(-dt < p < 0 and -dt < q < 0)
            self.assertEqual(dt % A, 0)
            self.assertEqual((dt-p) % W, 0)
            self.assertEqual((dt-q) % W, 0)
            r, f, t = (dt-p)//W, (dt-q)//W, dt//15
            self.assertEqual(L*f+(L-1)*r, 2*t)
            self.assertTrue((L-2)*r <= t <= (L+10)*r)

    def test_prefix(self):
        # The test limit is external. The observer has no step counter.
        program = (("decX", 0, 0),)
        states = list(islice(trace(program, 1), 4096))
        self.assertEqual(len(states), 4096)
        for (t, r, f), mode, bit in states:
            self.assertEqual(bit, (r if mode.phase < 6 else f) == particle(1, t))
            self.assertEqual(2*L*(t//A), L*((t-f)//W)+(L-1)*((t-r)//W))


if __name__ == "__main__":
    unittest.main()
