import unittest

from research.general.orbits.orbits import EXE, cone
from research.general.rule30.rule30 import Row
from research.tag_relay.sixteen.tag_relay_sixteen import DELAY, board, rail, replay


class Sixteen(unittest.TestCase):
    def test_direct(self):
        r = board(0)
        self.assertEqual((r.start, len(r.data), len(r.left), r.right), (-64, 175, 101, "0"))
        actual = set()
        for i in range(16):
            v = board(i)
            self.assertEqual(v.data[:64]+v.data[94:], r.data[:64]+r.data[94:])
            self.assertEqual((v.left, v.right), (r.left, r.right))
            actual.add(replay(i, backend="python")[2])
        self.assertEqual(len(actual), 16)

    def test_free_exteriors(self):
        n = 132
        for i in range(16):
            first = rail(n)-2
            v = Row(cone(board(i), first, 817), first, "10100", "1011")
            self.assertEqual(replay(i, n, row=v)[2], DELAY[i])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_long(self):
        for i in range(16):
            self.assertEqual(replay(i, 5752)[2], DELAY[i])
