"""Finite tables, raw-read fixture and independent command geometry."""

from random import Random
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_mate import (
    GATE, LANES, PIN, check, decide, decode, layout, lit, outgoing, plus,
    site, small, table, visits, wall,
)


class TestEscortMate(TestCase):
    def test_dimensions(self):
        d = 4326
        g = layout(d)
        self.assertEqual(g.load, 10885780530777600000)
        self.assertEqual(543348*g.period, 5913400135746391142400000)
        self.assertEqual(table(d, True).out.time, 4030127391233111616000000)
        self.assertEqual(lit(PIN), (0, -45002, 1))

    def test_tables(self):
        for d in (1, 24, 30, 4326):
            for side in (False, True):
                tab = table(d, side)
                for mode in range(16):
                    for bit in (False, True):
                        next_mode, v = decide(tab, mode, bit)
                        self.assertIn(next_mode, range(16))
                        self.assertGreater(v.time, 0)
                        self.assertLessEqual(v.rays, 2*v.time)
                        self.assertGreaterEqual(v.rays, 0)
                        if mode > 10:
                            self.assertEqual(mode, next_mode)
                            self.assertEqual(decide(tab, mode, False),
                                             decide(tab, mode, True))

    def test_short(self):
        queries = {lit(PIN): "0", site(GATE): "11"}
        end = plus(PIN, wall(10, -8))
        queries[lit(end)] = "1"
        for side in (False, True):
            r = 2*int(side)
            queries[site(plus(GATE, wall(r, 4)))] = "01"
            queries[lit(plus(PIN, wall(1+r, 4)))] = "1"
            queries[lit(plus(PIN, wall(4+r)))] = "1"
            it = outgoing(small(side), PIN, queries.__getitem__)
            self.assertEqual(next(it), plus(PIN, wall(7+int(side), -4)))
            self.assertEqual(next(it), end)
        streams = small(False), small(True)
        self.assertEqual(list(visits(streams, queries.__getitem__)),
                         [(PIN, False), (end, True)])
        self.assertEqual(list(visits(streams, {lit(PIN): "1"}.__getitem__)),
                         [(PIN, True)])

    def test_earlier_example(self):
        # Four labels. DecX applied to X=2, Y=1.
        n, w, k, p = check(24, 576, 84, 121)
        self.assertEqual((n, w), (2137, 1452))
        self.assertEqual(k+w, layout(24).scale*n)
        self.assertGreater(p.time, 10**20)

    def test_program(self):
        # Five labels. IncX, IncY, then drain X and Y.
        states = [(0, 1, 1), (1, 2, 1), (2, 2, 2), (2, 1, 2), (2, 0, 2),
                  (3, 0, 2), (3, 0, 1), (3, 0, 0), (4, 0, 0)]
        values = [pc+5*(13*7**k*2**x*3**y-12)
                  for k, (pc, x, y) in enumerate(states)]
        d = 30
        at = PIN
        phase = 0
        g = layout(d)
        for j, n, h in zip(values, values[1:], (3, 2, 12, 12, 6, 18, 18, 6)):
            self.assertEqual(decode(d, phase), (j%d, False, 0, 0))
            a = 42*d//h
            b = n-a*(j//d)
            m, w, _, p = check(d, j, a, b)
            self.assertEqual(m, n)
            self.assertEqual(h*m, 42*j+w)
            phase += g.load*m-g.pitch*j
            at = plus(at, wall(g.load*m-g.pitch*j, g.load*(j-m)))
            self.assertEqual(at, plus(PIN, wall(phase, g.load*(values[0]-m))))
            self.assertGreater(p.time, 0)
        self.assertEqual(decode(d, phase)[0]%5, 4)

    def test_large(self):
        rng = Random(991)
        d = 4326
        for h in LANES:
            for _ in range(32):
                j = rng.randrange(2**240)
                a = 42*d//h
                b = rng.randrange(a+1, 64*d)
                n, w, k, _ = check(d, j, a, b)
                self.assertEqual(h*n, 42*j+w)
                self.assertGreater(k, 1)


if __name__ == "__main__":
    main()
