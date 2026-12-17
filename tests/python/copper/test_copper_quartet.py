from itertools import combinations, product
from unittest import TestCase

from research.copper.chant.copper_chant import age, relay
from research.copper.quartet.copper_quartet import calibration, replay, tape
from research.track.beacon.track_beacon import distance, walk


class TestQuartet(TestCase):
    def test_commands(self):
        for h, n, x, y in product((0, 1, 2, 4), (0, 1, 3), (0, 1), (0, 1)):
            self.assertEqual(replay(h, n, x, y),
                             (int(not (x or y)), (10, 74, 74, 82)[2*x+y]))
            offset = (x << (16*(1 << h)+1)) + (y << (80*(1 << h)+1))
            self.assertEqual(age(0, tape(h, x, y)), age(0, tape(h, 0, 0))+offset)

    def check_trace(self, f, k):
        for r, s in combinations(range(k+1), 2):
            origin, rate = calibration(f, k, r, s)
            self.assertEqual(rate % 2, 1)
            for baseline in (0, 7, (41 << k)+9):
                date = baseline+(origin-baseline) % (4 << k)
                for x, y in product((0, 1), repeat=2):
                    offset = (x << r) + (y << s)
                    self.assertEqual(f(date+rate*offset), int(not (x or y)))

    def test_every_small_trace(self):
        for k in range(1, 3):
            half = 2 << k
            for bits in range(1 << half):
                def f(t):
                    return ((bits >> (t % half)) ^ (t // half)) & 1
                self.check_trace(f, k)

    def test_moving_rule30(self):
        for k in range(3, 12):
            rank = k+1
            pos = distance(rank)
            state = 3
            lookup = []
            for _ in range(4 << k):
                lookup.append(state >> pos & 1)
                state = walk(state, 1)
            self.check_trace(lambda t: lookup[t % len(lookup)], k)

    def test_station(self):
        for x, y in product((0, 1), repeat=2):
            b, width = replay(1, 0, x, y)
            self.assertEqual(relay(3, b, f"{width:b}")[1], 460 if b else None)
