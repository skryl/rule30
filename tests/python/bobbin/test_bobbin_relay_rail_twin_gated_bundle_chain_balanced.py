"""Independent slot arithmetic, contact paths and physical windows."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_balanced import (
    View, expected, install, observe, program,
)


class TestBalanced(TestCase):
    def test_period(self):
        for g, lines in [(1, (None,)), (3, ((0, 1), None)), (8, ((2, 3), (3, 0), None))]:
            words = program(g, lines)
            self.assertEqual(len(words), 8*g*len(lines))
            self.assertEqual(len(install(g, lines, 0).left), 45279*4*g*len(lines))
            for r, line in enumerate(lines):
                a, _ = (len(lines), r) if line is None else line
                earned = rear = 0
                for slot in range(4):
                    start = (4*r+slot)*2*g
                    records = words[start:start+2*g]
                    self.assertEqual(sum(records), g)
                    for preset in records:
                        earned += int(rear == 0)
                        rear = rear-1 if rear else preset
                    self.assertEqual(rear, 0)
                    if slot == 1:
                        self.assertEqual(earned, 3*g-(a*r+1))
                self.assertEqual(earned, 5*g-1)

    def test_rejected(self):
        for args in [(2, ()), (1, ((1, 1),)), (2, (None, None)),
                     (2, ((0, 2),)), (5, ((-1, 1),))]:
            with self.assertRaises(ValueError):
                program(*args)

    def test_payment(self):
        for b in range(2):
            cells, shot = expected(3, ((0, b), None), 0)
            self.assertEqual(shot.strike, View(248806, 365054))
            self.assertEqual(shot.release.time, 248806+30*b)
            self.assertEqual(cells[(248775, -115871, 1)], 1)
            self.assertEqual(cells[(248776, -115870, 1)], 0)
            self.assertEqual(cells[(248805, -115841, 1)], b)
            self.assertEqual(cells[(248806, -115840, 1)], 1)
            self.assertEqual(observe(3, 2, cells.pop), shot)
            self.assertFalse(cells)

    def test_unscaled(self):
        for d, a, b, i in product((1, 2, 3, 5), (0, 1, 4), (0, 1, 3), range(10)):
            g = max(2, a+2, d*(d-1)+1, a*(d-1)+1, d*(b-1)+2)
            lines = tuple(None if r == 2 else (a, b) for r in range(d))
            origin = View(10000, 25)
            cells, shot = expected(g, lines, i, origin)
            self.assertEqual(observe(g, d, cells.pop, origin), shot)
            self.assertFalse(cells)
            x, y = (d, i % d) if lines[i % d] is None else (a, b)
            self.assertEqual(shot.release.time-shot.start.time,
                             16+15*d*(1+x*(i//d)+y))


if __name__ == "__main__":
    main()
