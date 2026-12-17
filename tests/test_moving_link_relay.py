from itertools import product
from unittest import TestCase, skipUnless

from research.moving.link_relay.moving_link_relay import initial, replay
from research.general.orbits.orbits import EXE


class MovingLinkRelay(TestCase):
    def test_pins(self):
        for a, b in product((False, True), repeat=2):
            x, y = initial(2, a, b), initial(2, False, False)
            self.assertEqual(x.left, y.left)
            self.assertEqual(x.right, y.right)
            self.assertEqual({i for i in range(82, 322) if x[i] != y[i]},
                             {i for i, v in ((110, a), (175, b)) if v})

    def test_reference(self):
        for a, b in product((0, 1), repeat=2):
            outcome = 112 if a else 294 if b else None
            self.assertEqual(replay(0, a, b, "python"), ("python", outcome))
        self.assertEqual(replay(0, 0, 1, "python", diagnostic=True), ("python", None))

    def test_wrong_branch(self):
        with self.assertRaises(ValueError):
            replay(0, 1, 0, diagnostic=True)

    @skipUnless(EXE.is_file(), "make orbit_fast")
    def test_native(self):
        for n in (0, 1, 5, 13):
            for a, b in product((0, 1), repeat=2):
                mode, first = replay(n, a, b, tail="1100110")
                self.assertNotEqual(mode, "python")
                self.assertEqual(first, 112+129*n if a else 294+129*n if b else None)
            self.assertIsNone(replay(n, 0, 1, diagnostic=True, tail="01")[1])
