"""Forward replay for a single-depth-independent Twin row."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_bundle_chain as finite
from research.bobbin.relay import bobbin_relay_rail_twin_gated_bundle_chain_orbit as orbit
from research.bobbin.relay.bobbin_relay_rail_count import load
from research.bobbin.relay.bobbin_relay_rail_growth import PULSE
from research.general.orbits.orbits import sample


class OrbitTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = [orbit.compact(b) for b in (0, 1)]
        cls.traces = [orbit.observe(row, 6, 1)[1] for row in cls.rows]

    def test_pulse(self):
        for b in (0, 1):
            x = int(orbit.slab(b), 2)
            self.assertEqual(load(PULSE, x) % (1 << orbit.SPAN), x)
        self.assertNotEqual(orbit.slab(0), orbit.slab(1))

    def test_independent_depth(self):
        for b, row in enumerate(self.rows):
            self.assertEqual(row.start, 408-orbit.SPAN*(b+1))
            self.assertEqual(row.start+len(row.data)-1, 15118)
            self.assertEqual(row.left, orbit.slab(0)[::-1])
            self.assertEqual(row.right, "0")
            # A whole period at a common *absolute* phase in the background.
            start = 408-3*orbit.SPAN
            self.assertEqual("".join(str(row[start+k]) for k in range(orbit.SPAN)),
                             orbit.slab(0))

    def test_finite_alignment(self):
        # The finite compiler uses inverse preparation. Compare its full
        # matching interval at the aligned time, including the complete slab.
        for b, row in enumerate(self.rows):
            y = finite.compact(b, 1)
            t = 28+15*786+finite.PREPARE
            _, (word,) = sample(y, [(t, t+408, 14711+orbit.SPAN)])
            self.assertEqual(word, row.data[-len(word):])

    def test_fixed_probes(self):
        self.assertEqual(orbit.debit(0), (780, 68))
        self.assertEqual(orbit.debit(1), (15645, -6863))
        for r in (0, 1, 24, 5000):
            self.assertEqual(orbit.probe(r, r), orbit.debit(r))
        a, b = self.traces
        self.assertTrue(all(v.debit and v.changed_zero for v in a))
        self.assertEqual(b[0], orbit.Visit(1, 1, 1, 1))
        self.assertEqual(b[1], orbit.Visit(1, 1, 0, None))

    def test_growth_after_refusal(self):
        for j, visits in enumerate(self.traces, 1):
            for r, v in enumerate(visits):
                self.assertEqual(v.front, 1+max(0, r-j))
                self.assertEqual(v.rear_positive, int(j > r))
                self.assertEqual(sum(w.rear_positive for w in visits[r:]), max(0, j-r))

    def test_exact_zero(self):
        y = orbit.encode(0, 0)
        self.assertEqual(y.start, 408)
        self.assertEqual(orbit.observe(y, 4, 0)[1],
                         tuple(orbit.Visit(r, 0, 1, 1) for r in range(4)))

    def test_python(self):
        for row, visits in zip(self.rows, self.traces):
            self.assertEqual(orbit.observe(row, 2, 1, backend="python")[1], visits[:2])

    def test_errors(self):
        with self.assertRaises(ValueError):
            orbit.encode(0, -1)
        with self.assertRaises(ValueError):
            orbit.compact(2)
        with self.assertRaises(ValueError):
            orbit.observe(self.rows[0], 0, 1)
        with self.assertRaises(ValueError):
            orbit.probe(-1, 0)


if __name__ == "__main__":
    unittest.main()
