import itertools
import unittest

from research.compass_growth.counter_line.compass_growth_counter_line import (
    EXAMPLE, LEFT, OPS, apply, compile_line, driver, encode, pack, profile,
    replay, site, source, trace, unpack,
)
from research.general.orbits.orbits import EXE, sample
from research.two_ray.overview.two_ray import State


class TestControlLine(unittest.TestCase):
    def test_every_pair_of_boolean_maps(self):
        maps = list(itertools.product(range(2), repeat=2))
        for f, g in itertools.product(maps, repeat=2):
            ps = driver(*f), driver(*g)
            a, b = encode(ps, 0), encode(ps, 1)
            self.assertEqual(a.left, LEFT)
            self.assertEqual(a.start, 6)
            self.assertEqual(len(a.data), 8+105*2)
            self.assertEqual(a.data[:-1], b.data[:-1])
            self.assertEqual(site(2, 0), a.start+len(a.data)-1)
            for x in (0, 1):
                r = trace(ps, x, "python")
                self.assertEqual(r.values, (x, f[x], g[f[x]]))
                alt = trace(ps, x, "python", 1)
                self.assertEqual(alt.values, (x, 1-f[x], g[1-f[x]]))

    def test_empty_line_and_late_controls(self):
        for x in (0, 1):
            self.assertEqual(trace((), x, "python").first, None if x else 26)
            ps = (driver(1, 0),)*8
            for t in range(9):
                r = trace(ps, x, "python", t)
                self.assertEqual(r.values[-1], 1-x)
                self.assertEqual(r.first, r.deadline if x else None)

    def test_symbolic_offsets(self):
        for ops in itertools.product(OPS, repeat=3):
            table = tuple((op, 0, 0) for op in ops)
            machine = source(table)
            for x, y in ((0, 0), (0, 2), (3, 0), (4, 6)):
                c = State(0, x, y)
                for axis, threshold in profile(table, 20):
                    op = machine[c.pc][0]
                    flag = threshold is not None and (x, y)[axis] <= threshold
                    self.assertEqual(flag, op.startswith("dec") and (c.x, c.y)[axis] == 0)
                    c = c.step(machine)

    def test_dynamic_exit_phase_same_calendar(self):
        results = []
        for x, y in ((2, 1), (1, 2)):
            w = pack(EXAMPLE, x, y)
            self.assertEqual(unpack(w), (EXAMPLE, x, y))
            r, states = replay(w, "python")
            results.append((r.values.index(0), r.first))
            for t, c in enumerate(states):
                self.assertEqual(r.values[t], int(c.pc != len(EXAMPLE)))
        self.assertEqual(results, [(8, 6714), (5, 6714)])

    def test_alternative_and_forever_quiet_families(self):
        for table in ((("incX", 0, 1),), (("decY", 0, 0),),
                      (("incY", 0, 0), ("decY", 0, 1), ("incX", 0, 0))):
            for x, y in ((0, 0), (1, 2)):
                w = pack(table, x, y)
                r, _ = replay(w, "python")
                self.assertIsNone(r.first)
                ps = compile_line(*unpack(w))
                alt = trace(ps, 1, "python", len(ps)//2)
                self.assertEqual(alt.first, r.deadline)
                self.assertTrue(all(not v for v in alt.values[len(ps)//2:]))

    def test_binary_inputs_and_pin_locations(self):
        for invalid in ("", "1", "0", "001", "x"):
            with self.assertRaises(ValueError):
                unpack(invalid)
        with self.assertRaises(ValueError):
            pack((), 0, 0)
        with self.assertRaises(ValueError):
            pack(EXAMPLE, 1, -1)
        ps = (driver(1, 0), driver(0, 0), driver(1, 1), driver(0, 1))
        for x in (0, 1):
            z = encode(ps, x)
            _, cells = sample(z, [(i, site(4, i)-2, 3) for i in range(4)], "python")
            for pins, bits in zip(ps, cells):
                self.assertEqual(bits, "".join(map(str, pins))+str(x))
                x = apply(pins, x)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        w = pack(EXAMPLE, 2, 1)
        a, b = replay(w), replay(w, "python")
        self.assertEqual(a[0].values, b[0].values)
        self.assertEqual(a[0].first, b[0].first)
        self.assertEqual(a[1], b[1])
