from itertools import product
from unittest import TestCase, skipUnless

from research.moving.link_reload.moving_link_reload import replay, rewind
from research.general.orbits.orbits import EXE


class MovingLinkReload(TestCase):
    def test_inverse(self):
        for n in range(1, 8):
            for bits in product("01", repeat=n):
                for pair in range(4):
                    x = list(map(int, rewind(bits, pair)))
                    actual = [a ^ (b | c) for a, b, c in zip(x, x[1:], x[2:])]
                    self.assertEqual(actual, list(map(int, bits)))

    def test_paths(self):
        self.assertEqual(replay(False, False, backend="python")[1:],
                         (12, [91, 84, 78, 74, 69, 59, 55, 43, 38, 33, 29], "10"))
        self.assertEqual(replay(True, False, backend="python")[1:],
                         (10, [91, 84, 78, 74, 69, 51, 39, 26, 22], "01"))
        self.assertEqual(replay(False, True, backend="python")[1:],
                         (7, [50, 43, 37, 33, 28, 18], "01"))
        self.assertEqual(replay(True, True, backend="python")[1:],
                         (4, [35, 29, 22], "01"))

    @skipUnless(EXE.is_file(), "make orbit_fast")
    def test_native(self):
        for early, here, pair in product((False, True), (False, True), range(4)):
            mode, _, _, bits = replay(early, here, pair)
            self.assertNotEqual(mode, "python")
            self.assertEqual(bits, "01" if early or here else "10")
