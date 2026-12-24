"""Candidate starts of the straight-line counter interpreter."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_spine import (
    advance, beam, beat, plus, tap, wire,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_spine_atlas import (
    center, itinerary, stop_lane,
)


class AtlasTest(TestCase):
    def test_coordinates(self):
        for g, d in ((6, 2), (59, 7), (1191078146, 4314)):
            for i, k in product((0, 1, 87, 10**11), (0, 2, 9, 10**19)):
                start = beam(g, d*k)
                rel = beat(g, i+k, (5*g-1+d)*(i+k))
                self.assertEqual(center(g, d, i, k), tap(plus(start, rel)))
                self.assertEqual(stop_lane(g, d, i, k),
                                 tap(plus(plus(start, rel), wire(g, None))))

    def test_families(self):
        for g, lines in [(6, ((4, 2), None)), (10, (None, (6, 4))),
                         (25, ((5, 6), (6, 7), None))]:
            d = len(lines)
            for i, k in product(range(4), range(12)):
                cells, target = itinerary(g, lines, i, k)
                line = lines[(i+k) % d]
                self.assertEqual(cells[stop_lane(g, d, i, k)], int(line is not None))
                if line is not None:
                    a, b = line
                    self.assertEqual(target, beam(g, d*(a*((i+k)//d)+b-i)))
                self.assertEqual(advance(g, d, beam(g, d*k), cells.pop), target)
                self.assertFalse(cells)

    def test_extraneous(self):
        lines = ((4, 2), None)
        visits = []
        k = 0
        for _ in range(7):
            visits.append(k)
            self.assertIsNotNone(lines[k % 2])
            k = 2*k+2
        self.assertEqual(visits, [0, 2, 6, 14, 30, 62, 126])
        for k in range(1, 15, 2):
            self.assertNotIn(k, visits)
            bits, result = itinerary(6, lines, 0, k)
            self.assertIsNone(result)
            self.assertEqual(bits[stop_lane(6, 2, 0, k)], 0)

    def test_bad_locations(self):
        for params in [(1, 1, 1, 1), (3, 0, 0, 0), (6, 2, -1, 5), (6, 2, 0, -1)]:
            with self.assertRaises(ValueError):
                center(*params)


if __name__ == "__main__":
    main()
