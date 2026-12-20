from itertools import product
import unittest

from research.general.grid_revisit import grid_revisit_visit_quad_second as second
from research.general.orbits.orbits import EXE


class SecondTest(unittest.TestCase):
    def test_stock(self):
        for u in (1, 4, 8):
            for p, q in product(range(2), repeat=2):
                slot = second.stock(u, p, q)
                self.assertEqual(len(slot), 152*u+800+56+42)
        with self.assertRaises(ValueError):
            second.stock(0, 1, 0)

    def check_run(self, u, b, c, h, p, q, flip):
        engine, out = second.replay(u, b, c, h, p, q, flip=flip)
        self.assertNotEqual(engine, "python")
        y = c ^ (b & h)
        delivered = y ^ flip
        self.assertEqual(out, second.Report(y, 2 if delivered else 2+u, 0,
                                            f"{p}{q}10", delivered, q ^ ((1-delivered) & p)))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the two-register replay")
    def test_all_five_inputs(self):
        for args in product(range(2), repeat=5):
            with self.subTest(inputs=args):
                self.check_run(1, *args, False)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the two-register replay")
    def test_intervention_with_remaining_pulses(self):
        for u, h in ((4, 1), (5, 0), (8, 1)):
            for flip in (False, True):
                self.check_run(u, 1, 0, h, 1, 0, flip)


if __name__ == "__main__":
    unittest.main()
