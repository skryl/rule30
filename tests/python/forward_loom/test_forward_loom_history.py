import unittest

from research.compass_queue.flare_focus.compass_queue_flare_focus import raw_origin, tap
from research.compass.tally.compass_tally import evolve
from research.forward_loom.history.forward_loom_history import adjust, index, label, recover
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Program


class HistoryTest(unittest.TestCase):
    def test_ordinary_phase(self):
        origin = raw_origin(Program(("1", "")))
        for k in range(1, 7):
            a = tap(origin, k)
            x = int(cone(origin.row, a, origin.right)[::-1], 2)
            seen = {}
            for t in range(8 << k):
                residue = t % (1 << k)
                self.assertEqual(seen.setdefault(x, residue), residue)
                x = evolve(x, 1)

    def test_shared_spacing(self):
        for n in (1, 2, 56, 70, 224, 1218):
            for z in (0, 1, 1807, (1 << (5*n))+333):
                for m in {0, 1, n//2, n-1, n}:
                    value = label(n, z, m) % (1 << (3*(n+3)))
                    self.assertEqual(recover(value, lambda _: z), (n, m))
                    self.assertEqual(index(n, z, m)-index(n, z, 0), m << (n+1))

    def test_all_small(self):
        seen = set()
        for n in range(1, 120):
            for m in range(n+1):
                x = label(n, n**4+1, m)
                self.assertNotIn(x, seen)
                seen.add(x)
                self.assertEqual(recover(x, lambda k: k**4+1), (n, m))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            adjust(-1, 2)
        with self.assertRaises(ValueError):
            index(2, 0, 3)
        with self.assertRaises(ValueError):
            recover(0, lambda _: 0)
