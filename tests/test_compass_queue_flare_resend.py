import unittest

from research.compass_queue.flare_resend.compass_queue_flare_resend import PROGRAM, fuel, install, opening, replay, tap
from research.general.orbits.orbits import sample


class Resend(unittest.TestCase):
    def test_literal(self):
        x, y = install(0, "0"), install(0, "1")
        self.assertEqual(x.left, y.left)
        self.assertEqual(x.right, y.right)
        self.assertEqual([i for i in range(-143, 180) if x[i] != y[i]], [29])
        self.assertEqual(list(PROGRAM.states("0", 2)), [(0, "0"), (0, "")])
        self.assertEqual(list(PROGRAM.states("1", 8)), [(0, "1")]*9)
        self.assertEqual([tap(fuel("1"), i) for i in (1, 4, 7)], [20, 15, 9])
        for b in "01":
            _, raw = sample(install(0, b), [(0, 29, 1), (98, 122, 1), (882, 900, 1)])
            self.assertEqual(raw, [b]*3)

    def test_open(self):
        phases = opening()
        self.assertEqual(len(phases), 12)
        self.assertEqual(phases[-1], phases[0] | {0x05A, 0x85A})
        self.assertTrue(all((y >> 9) & 1 == 0 for y in phases[-1]))

    def test_flights(self):
        for n in (0, 1, 13):
            self.assertEqual(replay(n, "0").arrivals, ())
            hit = replay(n, "1")
            self.assertEqual(hit.arrivals, (20, 504))
            self.assertEqual(hit.first_pair_end, 534+26*n)
            self.assertEqual(hit.first_spatial, 535+26*n)
            edit = replay(n, "1", edit=True)
            self.assertEqual(edit.arrivals, (20, 537))
            self.assertEqual(edit.first_pair_end, 567+26*n)
            self.assertEqual(edit.first_spatial, 568+26*n)

    def test_python(self):
        self.assertEqual(replay(0, "1", backend="python").caught, 504)
        self.assertEqual(replay(0, "1", edit=True, backend="python").caught, 537)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            install(0, "")
        with self.assertRaises(ValueError):
            replay(0, "0", edit=True)
        with self.assertRaises(ValueError):
            install(-1, "1")
