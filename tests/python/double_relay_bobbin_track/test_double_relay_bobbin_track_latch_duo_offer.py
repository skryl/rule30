from itertools import product
from unittest import TestCase

from research.double_relay_bobbin_track.latch_duo_offer.double_relay_bobbin_track_latch_duo_offer import (
    Visit, address, heartbeat, install, reached, slots, tick,
)
from research.flare.first.flare_first import bit
from research.general.orbits.orbits import cone, sample


class OfferTests(TestCase):
    def test_three_independent_products(self):
        for a, b, c, d, e, f in product((0, 1), repeat=6):
            row = install([(1, a, b)], terminal=(2, c, d, e, f))
            dates = [297, 1012, 1034]
            answers = [1-a*b, c*d, e*f]
            vals = [Visit(t, v) for t, v in zip(dates, answers)]
            expected = vals[:answers.index(1)+1] if any(answers) else vals
            self.assertEqual(reached(row, dates), expected)
            last = expected[-1].date if any(answers) else None
            trace = slots(row, 1111)
            self.assertEqual(trace, "0"*(last//11)+"1" if last else "0"*102)
            self.assertEqual(heartbeat(row, 1111), last+28 if last else None)

    def test_variable_gaps(self):
        for n in (1, 2, 4, 8, 16):
            row = install([(j, 1, int(j != n)) for j in (1, 2, 4, 8, 16)])
            dates = [tick(j) for j in (1, 2, 4, 8, 16) if j <= n]
            readings = reached(row, dates)
            self.assertEqual(readings, [Visit(t, int(t == tick(n))) for t in dates])
            self.assertEqual(heartbeat(row, dates[-1]+30), tick(n)+28)
            _, prefix = sample(row, [(t, -20, 37) for t in dates])
            self.assertEqual(set(prefix), {"".join(str(bit(38+k)) for k in range(-20, 17))})

    def test_one_cell_contact(self):
        row = install([(3, 1, 1), (12, 1, 0)])
        for n in (0, 1, 3, 4, 11):
            t = tick(n)
            self.assertEqual(heartbeat(row, t+40, flip=(t, 17)), t+28)
        self.assertEqual(heartbeat(row, tick(12)+30), tick(12)+28)
        self.assertIsNone(heartbeat(row, tick(12)+28, flip=(tick(12), 17)))

    def test_literal_layout(self):
        blank = install([])
        for a, b in product((0, 1), repeat=2):
            row = install([(3, a, b)])
            self.assertEqual(cone(row, address(3), address(3)+2), f"{1-a}{b}")
            for j in (-1, 0, 1, 2, 4, 5):
                self.assertEqual(cone(row, address(j), address(j)+2), "01")
        self.assertEqual(slots(blank, 4400, backend="python"), "0"*401)
        self.assertIsNone(heartbeat(blank, 4400))

    def test_invalid(self):
        for offers in ([(1, 0, 1), (1, 1, 1)], [(-1, 1, 0)], [(0, 2, 1)]):
            with self.assertRaises(ValueError):
                install(offers)
        with self.assertRaises(ValueError):
            install([(2, 1, 1)], terminal=(2, 0, 0, 1, 0))
