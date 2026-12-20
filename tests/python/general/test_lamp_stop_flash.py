"""Three simultaneous lows or eight recent latch samples."""
from itertools import product
import unittest

from research.general.lamp_stop import flash, instant, station


class StopOnLatch(unittest.TestCase):
    def test_plane(self):
        for word in map("".join, product("01", repeat=4)):
            with self.subTest(word=word):
                results = flash.plane(word)
                expected = [None] if "1" in word[1::2] else [91, None, 91]
                self.assertEqual([q.tick for q in results], expected)

    def test_first_match(self):
        _, rows = instant.raw("1010", 250, "python", ())
        self.assertEqual(flash.flash(rows), 91)
        self.assertIsNone(flash.flash(rows[:91]))
        self.assertEqual(flash.watch(r[22] for r in rows[:92])[0], 91)
        self.assertEqual(flash.watch(r[22] for r in rows[:91]), (None, None))
        self.assertIsNotNone(flash.flash(rows[92:]))

    def test_classes(self):
        for machine, word, tick, code in (
            (station.pairs, "0001", 1290, "01001000"),
            (station.queue, "1", 619, "10100010"),
        ):
            with self.subTest(word=word):
                p = flash.ordinary(machine.encode(word))
                self.assertEqual((p.tick, p.word, p.report), (tick, code, tick+29))

    def test_late(self):
        p = flash.ordinary(station.install(station.board().initial(66)), 11160)
        self.assertEqual((p.tick, p.report), (11069, 11098))
        self.assertIsNone(flash.ordinary(station.install(0x1AAA5A8E)).tick)

    def test_startup_and_horizon(self):
        with self.assertRaises(ValueError):
            flash.ordinary(station.install(station.ARMED | (39 << 20)))
        with self.assertRaises(ValueError):
            flash.ordinary(station.queue.encode("1"), 630)


if __name__ == "__main__":
    unittest.main()
