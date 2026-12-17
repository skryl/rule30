import unittest
from itertools import product

from research.track.singleton import track_singleton as tg


class SingletonTests(unittest.TestCase):
    def test_codes(self):
        for k in range(16):
            pos = tg.Position(k)
            d, goal = pos.layout
            for n in range(24):
                for bit in (0, 1):
                    tape = str(bit)+"0"*(n-1) if n else ""
                    self.assertEqual(pos.rank, 3*(k+d)+1)
                    self.assertEqual(pos.age(tape, 3) % (1 << (3*k+1)), 1 << (3*k))
                    self.assertEqual(pos.pointer(n) == 0, not n or n > goal)
                    self.assertEqual(pos.pointer(n) == pos.unit, 0 < n == goal)
                    expected = None if 0 < n < goal else 1-int(0 < n == goal and bit)
                    self.assertEqual(pos.contact(tape), expected)

    def test_wait(self):
        for k, u, v, a, b in product(range(8), ("0", "1", "11", "10010", "01011"),
                                     ("", "010", "1011"), range(4), range(4)):
            pos = tg.Position(k)
            t = pos.delay(len(u), tg.tip(u), tg.tip(u[1:]), v, a, b)
            self.assertGreater(t, 0)
            self.assertEqual(pos.age(u, a)+t, tg.Position(k+1).age(u[1:]+v, b))

    def test_source(self):
        path = list(tg.visits("00100", "00000", 300))
        self.assertEqual(len(path), 201)
        self.assertEqual([(k, v, r) for k, v, r, c in path if c == 0],
                         [(170, "1000000000", 601), (180, "10000000", 601), (190, "1000000000", 601)])
        self.assertEqual([k for k, _, _, c in path if c is None], [194, 196, 198])
        live = list(tg.visits("00100", "00100", 1200))
        self.assertEqual(len(live), 1201)
        self.assertTrue(all(c == 1 for _, _, _, c in live))

    @unittest.skipUnless(tg.EXE.is_file(), "make orbit_fast")
    def test_replay(self):
        for mode in ("scalar", "auto"):
            observed = [(b, t, k, seen[1:]) for b, t, k, seen in tg.fixture(mode)]
            quiet = (None, None, None)
            self.assertEqual(observed, [(0, 0, 17, quiet), (0, 1, 25, quiet), (1, 0, 25, quiet),
                                        (1, 1, 33, (6846, 6872, 7098))])


if __name__ == "__main__":
    unittest.main()
