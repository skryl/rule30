"""Causal scheduling, independent clock turns and unique pulse contacts."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort import (
    ZERO, beat, clock, plan, plus, tap, trial,
)


class TestEscort(TestCase):
    def check_path(self, g, lines, i, steps):
        cells, expected = plan(g, lines, i, steps)
        seen = []

        def read(at):
            seen.append(at[0])
            return cells.pop(at)

        self.assertEqual(trial(g, len(lines), read, steps), expected)
        self.assertFalse(cells)
        self.assertEqual(seen, sorted(seen))
        return expected

    def test_traces(self):
        for g, lines in [
            (5, ((3, 1),)), (6, ((4, 1), None)),
            (10, (None, (6, 4))), (8, ((4, 2), (4, 3))),
            (25, ((5, 6), (6, 7), (7, 8))),
        ]:
            for i in range(6):
                self.check_path(g, lines, i, 4)

    def test_clock(self):
        for g, d in [(5, 1), (25, 3), (1191078146, 4314)]:
            for i in range(8):
                steps = clock(g, d)
                p = plus(ZERO, next(steps).stride)
                for _ in range(i):
                    move = steps.send(True)
                    self.assertFalse(move.returning)
                    p = plus(p, move.stride)
                self.assertEqual(p, beat(g, 2*d*i, (5*g-1)*2*d*i+d*i))
                turned = steps.send(False)
                self.assertTrue(turned.returning)
                self.assertEqual(turned.stride, ZERO)
                for _ in range(3):
                    move = next(steps)
                    self.assertTrue(move.returning)
                    self.assertEqual(move.stride, beat(g, 1, 5*g-2))

    def test_contacts(self):
        g, d, a = 10, 2, 5
        e = 5*g-1
        for c, i in product(range(1, 6), range(9)):
            data = {}
            guide = {}
            for t in range(12):
                r = i+c+(2*d-1+a)*t
                data[tap(beat(g, r, e*r+d*i-c-a*t))] = t
            for m in range(65):
                r = 2*d*i+m
                guide[tap(beat(g, r, e*r+d*i-m))] = m
            self.assertEqual([(data[p], guide[p]) for p in data.keys() & guide.keys()],
                             [(i, a*i+c)])

    def test_terminal(self):
        points = self.check_path(6, ((4, 1), None), 0, 10)
        self.assertEqual(points, [ZERO, beat(6, 2, 56), None])
        self.assertEqual(self.check_path(6, ((4, 1), None), 7, 10), [ZERO, None])


if __name__ == "__main__":
    main()
