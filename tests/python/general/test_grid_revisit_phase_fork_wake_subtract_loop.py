"""Recirculation, single-site release, and live edits on both data rays."""

from itertools import product
import unittest

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_loop as loop
from research.general.orbits.orbits import EXE, cone


class Install(unittest.TestCase):
    def test_one_pin(self):
        d = loop.install(None, 0, 0)
        for k in (0, 1, 5):
            x = loop.install(k, 0, 0)
            y = cone(d, x.start, x.start+len(x.data))
            i = loop.query(4*k)-x.start
            self.assertEqual(y[:i]+"0"+y[i+1:], x.data)
            self.assertEqual(y[i], "1")
            self.assertEqual(x.right, d.right)
        for v in range(4):
            self.assertEqual(loop.install(None, 0, v).data[3:], d.data[3:])


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class OnOrbit(unittest.TestCase):
    def check(self, k, c, v, flip=None):
        _, updates = loop.replay(k, c, v, cycles=401, flip=flip)
        current = (v+1) % 4
        for n, u in enumerate(updates):
            self.assertEqual(u.before, current)
            if flip and n == flip[0]:
                current ^= 1 << flip[1]
            control = c if k is not None and n == 135*k+1 else 1
            self.assertEqual(u.window[3:], f"{control}01")
            if control:
                self.assertEqual(u.window[1], "0")
            current = (current-control) % 4
            self.assertEqual(u.after, current)

    def test_command(self):
        for c, v in product((0, 1), range(4)):
            self.check(v % 3, c, v)
        self.check(None, 0, 1)

    def test_edits(self):
        for k, bit in product((None, 2), (0, 1)):
            self.check(k, bit, 3, (107, bit))
        self.check(1, 1, 2, (135, 1))


if __name__ == "__main__":
    unittest.main()
