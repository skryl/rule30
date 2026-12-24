"""Check a solid, unit-speed boundary against the unchanged two-probe reader."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_bundle_chain_edge as edge
from research.bobbin.relay import bobbin_relay_rail_twin_gated_bundle_chain_probes as probes


class EdgeTest(unittest.TestCase):
    def test_every_tick(self):
        for d in (1, 2, 3):
            p, width, ticks = edge.clock(d)
            x = edge.endpoint(d, 17, 0)
            last = x
            for t in range(1, ticks+1):
                now = edge.endpoint(d, 17, t)
                self.assertIn(last-now, (0, 1))
                last = now
            self.assertEqual(last-x, ticks-width*p)

    def test_only_position_and_phase(self):
        for d in (1, 2, 6, 24, 4320):
            p, width, ticks = edge.clock(d)
            for t in [0, 1, 780, 781, ticks-1, ticks, ticks+1, 10**12]:
                i = 11111
                a = edge.endpoint(d, i, t)
                self.assertEqual(edge.endpoint(d, i, t+ticks), a+ticks-width*p)
                self.assertEqual(edge.endpoint(d, i+23, t+345), a+345)
                read = edge.field(d, i)
                self.assertTrue(read(probes.Port(t, a)))
                self.assertFalse(read(probes.Port(t, a+1)))

    def test_two_counter_input(self):
        # A loop and a jump out of the same program. The field is just a wall.
        table = probes.compile_cm([("decX", 4), "incX", ("decX", 0)])
        i = probes.encode(3, 0, 0, 0)
        j = probes.encode(3, 0, 1, 0)
        self.assertEqual([f.alarm for f, _ in edge.run(table, i, 15)], [False]*15)
        self.assertEqual([f.alarm for f, _ in edge.run(table, j, 3)], [False, True, True])

    def test_different_strides(self):
        for table in [((1, 0),), ((1, 0), (1, 2)), ((2, 3), (0, 3), (4, 4))]:
            for i in range(23):
                value = i
                for fetch, run in edge.run(table, i, 9):
                    self.assertEqual(fetch.residue, value % len(table))
                    self.assertEqual(fetch.residue, run.residue)
                    value = probes.evaluate(table, value)

    def test_same_raw_reads(self):
        _, bits, p = edge.compare(((1, 0), (1, 2)), 1, 1)
        self.assertGreater(bits, 3)
        self.assertEqual(p, probes.witness(((1, 0), (1, 2)), 1, 1)[1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            edge.clock(0)
        with self.assertRaises(ValueError):
            edge.compare(((1, 0),), 1, 0)


if __name__ == "__main__":
    unittest.main()
