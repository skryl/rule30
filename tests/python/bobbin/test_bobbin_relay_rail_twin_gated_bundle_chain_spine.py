"""Serial traces, global reference invariance, and accelerated arithmetic."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_spine import (
    View, beam, on_line, plan, trial,
)


class TestSpine(TestCase):
    def test_paths(self):
        for g, lines in [
            (5, ((3, 1),)), (6, ((4, 1), None)),
            (10, (None, (6, 4))), (8, ((4, 2), (4, 3))),
            (25, ((5, 6), (6, 7), (7, 8))),
        ]:
            for i in range(6):
                cells, points = plan(g, lines, i, 4)
                seen = []

                def line(width, p):
                    seen.append(p)
                    return on_line(width, p)

                self.assertEqual(trial(g, len(lines), cells.pop, 4, line), points)
                self.assertFalse(cells)
                self.assertTrue(all(a.time <= b.time for a, b in zip(seen, seen[1:])))
                for p in points:
                    if p is not None:
                        self.assertTrue(on_line(g, p))

    def test_reference(self):
        for g, n in product((5, 19, 1191078146), (0, 9, 10**20)):
            p = beam(g, n)
            self.assertTrue(on_line(g, p))
            self.assertFalse(on_line(g, View(p.time+1, p.rays)))
            self.assertFalse(on_line(g, View(p.time, p.rays+1)))

    def test_clock(self):
        for labels, x, y, ticks in product((1, 2, 719), range(4), range(4), (0, 1, 6)):
            f = 13*7**ticks
            pc, target = labels-1, labels//2
            n = f*2**x*3**y-12
            i = pc+labels*n
            d = 6*labels
            q, r = divmod(i, d)
            u = r//labels
            self.assertEqual((u % 2 == 0, u % 3 == 0), (x > 0, y > 0))
            for factor, digit, xx, yy in [
                (12, 2*u, x+1, y), (18, 3*u, x, y+1),
                (3, u//2, x-1, y) if x else (6, u, x, y),
                (2, u//3, x, y-1) if y else (6, u, x, y),
            ]:
                a = labels*7*factor
                b = target+labels*(7*digit+14*factor-12)
                self.assertGreaterEqual(a, d+2)
                self.assertGreater(b, a)
                self.assertGreater(d*b, a*r)
                self.assertEqual(a*q+b, target+labels*(7*f*2**xx*3**yy-12))

    def test_stop(self):
        cells, points = plan(6, ((4, 1), None), 0, 10)
        self.assertEqual(points, [View(0, 0), beam(6, 2), None])
        self.assertEqual(trial(6, 2, cells.pop, 10), points)
        self.assertFalse(cells)


if __name__ == "__main__":
    main()
