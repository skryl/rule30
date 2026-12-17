"""The finite and repeating Oak menus, with full stationary traces."""

import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.oak.hidden_tile_oak import (
    LEFT, PART, PERIOD, anchor, delay, found, install, length, prefix, replay, script,
)
from research.hidden_tile.oak_detector.hidden_tile_oak_detector import WORD
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class DetectorTests(unittest.TestCase):
    def test_pattern(self):
        self.assertEqual(len(PART), 31291)
        self.assertEqual(PART, WORD)
        self.assertEqual(len(LEFT), 101)
        self.assertEqual(tuple(found("101"+PART+"01"+PART)), (3, 31296))
        for i in range(1000):
            self.assertTrue(99569+1071028*i <= length(i) <= 99669+1071028*i)
            self.assertEqual((100-10*anchor(i)-length(i)) % 101, 0)

    def test_cards(self):
        self.assertEqual(delay(3), ("01", "01", "01", "10"))
        self.assertEqual(script("01"), ("10", "10", "10", "01", "10", "01", "01"))
        with self.assertRaises(ValueError):
            delay(-1)
        with self.assertRaises(ValueError):
            script("2")
        with self.assertRaises(ValueError):
            prefix(("12",))


@unittest.skipUnless(all(a.is_file() for a in (EXE, PIN, PRELOAD)),
                     "needs hidden_tile_pin, preload_fast and orbit_fast")
class OakTests(unittest.TestCase):
    def test_finite(self):
        a = install(delay(0))
        b = install(delay(1))
        c = install(delay(1), 1)
        self.assertEqual((a.left, a.right), (b.left, b.right))
        self.assertEqual((b.left, b.right), (LEFT, "0"))
        self.assertEqual(b.data[:-2], c.data[:-2])
        self.assertEqual((b.data[-2:], c.data[-2:]), ("01", "11"))
        self.assertEqual(len(b.data), length(1)+2)
        self.assertEqual([i for i in range(-21664, 2) if a[i] != b[i]], [-7, -4])
        r = replay(delay(1), full=True)
        self.assertEqual((r.writers, r.hits), ("01", (166016,)))
        for name in ("writer", "child"):
            self.assertEqual(replay(delay(1), veto=(1, name)).hits, ())

    def test_recurrent(self):
        r = replay(("01", "10", "01"), recurrent=True)
        self.assertEqual((r.writers, r.hits), ("011", (166016, 319020)))

    def test_loaded(self):
        cards = script("1")
        a = replay(cards, selector=1)
        b = replay(cards, selector=0)
        c = replay(cards, selector=0, veto=(0, "child"))
        self.assertEqual((a.writers, a.triples), ("00111", (319020,)))
        self.assertEqual((b.writers, b.triples), ("11000", ()))
        self.assertEqual((c.writers, c.returns, c.triples), ("10111", "00111", (319020,)))


if __name__ == "__main__":
    unittest.main()
