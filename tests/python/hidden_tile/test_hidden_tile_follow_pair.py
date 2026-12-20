"""Independent input masks, simultaneous launches and a second tape read."""

from itertools import product
import unittest

from research import REPO_ROOT
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.follow.hidden_tile_follow_pair import (
    DATA, QUERY, install, replay, scatter, slot,
)
from research.hidden_tile.follow.hidden_tile_follow_pair_proof import lean


class Pair(unittest.TestCase):
    def test_certificates(self):
        for b, label in enumerate(("Data", "Query")):
            path = REPO_ROOT / f"Rule30/HiddenFollowPair{label}.lean"
            self.assertEqual(path.read_text(), lean(b))

    def test_disjoint(self):
        self.assertEqual((DATA & QUERY, DATA.bit_count(), QUERY.bit_count()), (0, 2, 14))
        base = int(slot(0, 0)[::-1], 2)
        for a, b in product(range(2), repeat=2):
            z = int(slot(a, b)[::-1], 2)
            self.assertEqual(z ^ base, a*DATA+b*QUERY)
        x = install("01", "10", "11010")
        self.assertEqual((x.start, len(x.left), len(x.right)), (16-390, 26, 390))
        self.assertEqual(x.data[390:], slot(0, 1)+slot(1, 0))
        with self.assertRaises(ValueError):
            install("00", "1", "")

    def test_idle(self):
        x = install("0101", "1010", "101")
        origin = x.start
        _, words = sample(x, [(t, origin+t, len(x.data)) for t in (0, 17, 34, 119)])
        self.assertEqual(words, [x.data]*4)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_independent_pins_and_competing_requests(self):
        for u, v, a, b, x, y in product("01", repeat=6):
            h = replay(u+v, a+b, scatter(x+y))
            if u == a == "1":
                self.assertEqual((h.tick, h.values), (1291, (x, x)))
            elif v == b == "1":
                self.assertEqual((h.tick, h.values), (3943, (y, y)))
            else:
                self.assertEqual((h.tick, h.values), (None, ()))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_same_board_different_queries(self):
        data = "1011"
        w = scatter("0110")
        for q, t, b in (("1111", 1291, "0"), ("0111", 6595, "1"),
                        ("0101", 9247, "0"), ("0100", None, None)):
            h = replay(data, q, w, diagnostic=True)
            self.assertEqual(h.tick, t)
            if t is not None:
                self.assertEqual((h.values, h.flipped), ((b, b), "0"))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_nonuniform_background_data(self):
        k = 10
        w = ["1"]*(17+34*k)
        w[-1] = "0"
        h = replay("1"*(k+1), "0"*k+"1", "".join(w))
        self.assertEqual((h.tick, h.values), (1291+2652*k, ("0", "0")))


if __name__ == "__main__":
    unittest.main()
