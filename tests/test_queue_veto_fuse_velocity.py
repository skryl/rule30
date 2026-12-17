import unittest

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.queue_veto.fuse_velocity.queue_veto_fuse_velocity import (
    SLOW, layout, prefixes, rebuild, saved, vertex,
)
from research.general.rule30.rule30 import Row


class VelocityTests(unittest.TestCase):
    def test_rebuild(self):
        rows = saved()
        shape = layout(rows)
        costs = [(r >> 14) % 8192 for r in rows]
        self.assertEqual(len(rows), 6829)
        self.assertEqual(sum(s for _, s in shape), 4032)
        self.assertEqual(max(n for n, _ in shape), 53)
        self.assertEqual(max(c for c in costs if c < SLOW), 3455)
        self.assertEqual(max(costs), SLOW+164)
        self.assertEqual(list(rebuild(shape)), rows)

    def test_orbits(self):
        rows = saved()
        bounds, states = prefixes(layout(rows))
        for phase, patch in ((0, "0"), (27, "101"*7), (122, "10001"*19)):
            west = "".join(bit(phase-1-i) for i in range(143))
            x = Row(patch, 0, west)
            windows = [(t, -t, 2*t+len(patch)+220) for t in range(96)]
            _, samples = sample(x, windows)
            for (t, a, _), cells in zip(windows, samples):
                k = next(i for i, v in enumerate(cells)
                         if v != bit(phase+39*t+a+i))
                p = (phase+39*t+a+k) % 143
                w = bytes(map(int, cells[k:k+53]))
                i = vertex(bounds, p, w)
                self.assertTrue(w.startswith(states[i][1]))
                if t:
                    links = {(rows[i] >> (80+44*j)) % 8192 for j in range(4)}
                    self.assertIn(last, links)
                last = i
