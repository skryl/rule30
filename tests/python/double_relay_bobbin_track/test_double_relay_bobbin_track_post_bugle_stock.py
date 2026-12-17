import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.double_relay_bobbin_track.post_bugle_stock.double_relay_bobbin_track_post_bugle_stock import (
    board, extra, geometry, pack, parse, replay,
)
from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.general.orbits.orbits import EXE


class StockTests(unittest.TestCase):
    def test_code(self):
        for k, (a, b), s in product((1, 2, 29), product((0, 1), repeat=2), ("", "01", "10010")):
            self.assertEqual(parse(pack(k, s, a, b)), (k, s, a, b))
            _, u = geometry(k, s)
            self.assertEqual((u % 101, (3966+u+extra(u)) % 101), (25, 46))
            self.assertLessEqual(extra(u), 6*u)
        self.assertEqual(parse(""), (1, "", 0, 0))

    def test_synchronization(self):
        cycle = ((2, 4), (88, 3), (74, 8), (55, 5), (39, 9), (19, 6))
        for i, (p, d) in enumerate(cycle):
            self.assertEqual((p-11-d) % 101, cycle[(i+1) % 6][0])
            for a, b in product((0, 1), repeat=2):
                for j in range(1, d+3):
                    a, b = stock(p-j) ^ (a | b), a
                self.assertEqual((a, b), (stock(p-d-13), stock(p-d-12)))
        self.assertEqual(sum(d for _, d in cycle), 35)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            parse("12")
        with self.assertRaises(ValueError):
            pack(0, "", 1, 1)
        with self.assertRaises(ValueError):
            replay("110", edit=1)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_generated_gate(self):
        w = pack(1, "01", 1, 1)
        result = replay(w)
        self.assertEqual(result.gates, ("01101", "01101", "01100", "01100"))
        self.assertEqual(result.hits, (64842,))
        self.assertEqual(result.stock_tick, 499122)
        changed = replay(w, edit=1)
        self.assertEqual(changed.gates, ("01101", "01101", "01101", "01101"))
        self.assertEqual(changed.hits, (203470,))
        edited_last = replay(w, edit=2)
        self.assertEqual(edited_last.hits, (64842, 203470))
        opposite = pack(1, "01", 0, 1)
        self.assertEqual(board(w, full=False).data[:-5], board(opposite, full=False).data[:-5])
        self.assertEqual(replay(opposite).hits, changed.hits)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_no_script(self):
        self.assertEqual(replay(pack(2, "", 1, 1)).hits, ())


if __name__ == "__main__":
    unittest.main()
