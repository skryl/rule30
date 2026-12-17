from unittest import TestCase

from research.forward_loom_bobbin.scale.forward_loom_bobbin_scale import LAYOUT, ROUTES, operand, run


class TestScale(TestCase):
    def test_routes(self):
        for name, (_, _, factor) in ROUTES.items():
            for n in (0, 1, 2, 17):
                self.assertEqual(operand(name, n), (4,)*(factor*n))

    def test_miss(self):
        self.assertEqual(len(LAYOUT), 45179)
        z = run(0)
        self.assertEqual((z.phase, z.empty), (2, True))
        e = run(0, edit=True)
        self.assertEqual(e[:4], z[:4])
        self.assertEqual((e.write, e.empty), (0, False))

    def test_decrement(self):
        for k in (1, 3):
            z = run(k)
            self.assertEqual((z.phase, z.write, z.units, z.empty), (0, 4, 2*5**(k-1), False))

    def test_domain(self):
        with self.assertRaises(ValueError):
            run(-1)
        with self.assertRaises(ValueError):
            run(1, edit=True)
