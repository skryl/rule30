from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.moving_reel.short.moving_reel_short import HORIZONTAL, VERTICAL, check, replay
from research.general.orbits.orbits import EXE
from research.general.recurrent.recurrent import _evolve


def center(x):
    return "".join(str((_evolve(x, j) >> (10-j)) & 1) for j in range(11))


class Local(TestCase):
    def test_all_continuations(self):
        prefix = int(HORIZONTAL[::-1], 2)
        self.assertEqual({center(prefix | (i << 14)) for i in range(128)}, {VERTICAL})
        self.assertNotEqual({center((prefix % (1 << 13)) | (i << 13)) for i in range(256)},
                            {VERTICAL})

    def test_reject_input(self):
        with self.assertRaises(ValueError):
            replay(2)


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build native replay and inverse")
class Native(TestCase):
    def test_witnesses(self):
        check()

    def test_local(self):
        self.assertEqual(replay(0).events, (14993, 41727))
        self.assertEqual(replay(1).events, ())

    def test_minimum(self):
        a, b = replay(0, 0), replay(1, 0)
        self.assertEqual(a.events, (22201, 48935))
        self.assertEqual(b.events, ())
        def words(x):
            return {x[i:i+10] for i in range(len(x)-9)}
        self.assertLessEqual(words(a.column), words(b.column))
