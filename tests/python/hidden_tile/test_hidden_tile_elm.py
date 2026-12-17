"""Stationary reads of a generated mark on the Oak cards."""
import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.elm.hidden_tile_elm import center, date, delay, install, replay, script
from research.hidden_tile.oak.hidden_tile_oak import LEFT
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class LayoutTests(unittest.TestCase):
    def test_menu(self):
        self.assertEqual(script("001"), ("10", "10", "10", "10", "10", "01", "10"))
        with self.assertRaises(ValueError):
            script("20")
        with self.assertRaises(ValueError):
            install(("12",))
        with self.assertRaises(ValueError):
            install((), 2)

    def test_alignment(self):
        self.assertEqual((center(0), date(0)), (99710, 634785))
        for n in range(1000):
            self.assertLessEqual(center(n)+2, 100227+1071028*n)
            self.assertEqual((center(n)+10*(153004*n+12965)-90) % 101, 0)


@unittest.skipUnless(all(a.is_file() for a in (EXE, PIN, PRELOAD)),
                     "needs hidden_tile_pin, preload_fast and orbit_fast")
class StationTests(unittest.TestCase):
    def test_selector(self):
        a, b = install(delay(0)), install(delay(0), 1)
        self.assertEqual((a.left, b.left, a.right, b.right), (LEFT, LEFT, "0", "0"))
        self.assertEqual(a.data[:-2], b.data[:-2])
        self.assertEqual((a.data[-2:], b.data[-2:]), ("01", "11"))
        r = replay(delay(0))
        self.assertEqual((r.writers, r.returns, r.sampled), ("1", "1", 634786))
        self.assertEqual((r.first_word, r.first_break), (634745, 634767))
        s = replay(delay(0), 1)
        self.assertEqual((s.writers, s.first_word, s.first_break), ("0", None, None))

    def test_vetos(self):
        for name, shift in (("writer", 0), ("child", 98)):
            r = replay(delay(0), veto=(0, name))
            self.assertEqual(r.flips[0][0], 8642+shift)
            self.assertEqual((r.writers, r.returns), ("1", "0"))
            self.assertEqual((r.first_word, r.first_break, r.sampled), (None, None, 634786))

    def test_second(self):
        r = replay(delay(1), through=166100)
        self.assertEqual((r.writers, r.returns), ("01", "01"))
        self.assertEqual((r.first_word, r.first_break), (None, None))


if __name__ == "__main__":
    unittest.main()
