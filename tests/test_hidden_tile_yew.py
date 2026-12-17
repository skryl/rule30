"""Both paths wake one literal Yew card, including after diagnostic edits."""
import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.yew.hidden_tile_yew import delay, install, lower, ray, replay
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class TimingTests(unittest.TestCase):
    def test_timing(self):
        for n in range(1000):
            self.assertEqual(delay(n, 0)-delay(n, 1), 101*(n+3))
            self.assertEqual(ray(n), -1339-423*n)

    def test_checks(self):
        with self.assertRaises(ValueError):
            lower("10", "01", 0)
        with self.assertRaises(ValueError):
            lower("10", "12", 125)
        with self.assertRaises(ValueError):
            install("01", "01", 125, selector=2)


@unittest.skipUnless(all(a.is_file() for a in (EXE, PIN, PRELOAD)),
                     "needs hidden_tile_pin, preload_fast and orbit_fast")
class ClaspTests(unittest.TestCase):
    def test_reception(self):
        a, b = [install("01", "01", 125, s) for s in (0, 1)]
        self.assertEqual(a.data[:-2], b.data[:-2])
        self.assertEqual((a.data[-2:], b.data[-2:]), ("01", "11"))
        self.assertEqual(len(a.data), 75889)
        for c in ("00", "01", "10", "11"):
            for s in (0, 1):
                r = replay(next_card=c, selector=s)
                self.assertEqual(r.next_selector, 1-s)
                self.assertEqual(r.next_value, int(c[1-s]))
                self.assertEqual(r.first_tick, 60242 if s else 73170)
                self.assertEqual(r.first_site, -15632 if s else -2704)

    def test_vetos(self):
        for name, pos in (("writer", (8642, -7958)), ("child", (8740, -7865))):
            r = replay(selector=1, veto=name)
            self.assertEqual((r.writer, r.departed, r.flips), (1, 0, (pos,)))
            self.assertEqual((r.first_tick, r.first_site, r.next_value), (73170, -2704, 1))

    def test_spacing(self):
        a = replay("10", "10", n=253, selector=0)
        b = replay("10", "10", n=253, selector=1)
        self.assertEqual((a.next_value, b.next_value), (1, 0))
        self.assertEqual(b.first_tick-a.first_tick, 2*12928)


if __name__ == "__main__":
    unittest.main()
