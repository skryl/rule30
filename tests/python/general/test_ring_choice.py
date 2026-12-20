"""Direct light cones and a common inverse sampler for a single cell."""
from itertools import product
from unittest import TestCase

from research.general.grid_wire.grid_wire import run
from research.general.ring_choice.ring_choice import search
from research.general.ring_scan.ring_scan import SINGLE, pack, trajectory


class RingChoice(TestCase):
    def test_forward(self):
        sch = search(2, 4)
        self.assertEqual((sch.ray, sch.spacing, sch.lags), (1, 6, (4, 3)))
        d = sch.aperture(1)
        for value, x in enumerate(sch.cells):
            actual = []
            for t, r in enumerate(run(lambda j: int(j == x), (1 << d), 0, (1 << d))):
                if (1 << d)-t in sch.lags:
                    actual.append(r[t-sch.ray])
            self.assertEqual(''.join(map(str, actual)), f'{value:02b}')

    def test_codebooks(self):
        self.assertIsNone(search(5, 18))
        for k, depth in [(1, 4), (2, 4), (3, 10), (4, 18), (4, 66), (5, 66)]:
            sch = search(k, depth)
            self.assertEqual(len(set(sch.cells)), 1 << k)
            self.assertEqual(list(sch.lags), sorted(set(sch.lags), reverse=True))
            for word in map(''.join, product('01', repeat=k)):
                self.assertEqual(sch.replay(word, 4), (word,)*4)
        self.assertEqual(search(4, 66).lags, (66, 65, 64, 63))

    def test_all_directions(self):
        # Recover the actual prefix from independent carry-state scans.
        rows = list(trajectory(SINGLE, 113))
        self.assertEqual(pack(rows[113].read(496)[448:]), 0xd52d7e30602d)
        for lane in range(4):
            observed = set()
            for i in range(48):
                values = []
                for j in range(4):
                    dt, dr = (j, (lane-1)*j) if lane else (0, j)
                    raw = rows[113-dt].read(800)
                    positions = [496+i+dr+48*r for r in range(5)]
                    self.assertEqual(len({raw[p] for p in positions}), 1)
                    values.append(raw[positions[0]])
                observed.add(tuple(values))
            self.assertEqual(len(observed), 16)
