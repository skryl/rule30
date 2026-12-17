from itertools import product
import unittest

from research.watch_head_canal.sluice.watch_head_canal_sluice import flight, moving_band, place, source


class SluiceTests(unittest.TestCase):
    def test_first_commands_and_times(self):
        self.assertEqual(place("").tick, 15240181139021327360)
        self.assertEqual(place("").report, 6070085604894865054844386)
        for m in range(8):
            prefixes = ["".join(w) for w in product("01", repeat=m)]
            sites = [place(w) for w in prefixes]
            self.assertEqual(len({p.tick for p in sites}), len(prefixes))
            self.assertEqual(len({p.mouth for p in sites}), len(prefixes))
            self.assertEqual(len({p.index for p in sites}), m+1)
            self.assertEqual(len({(p.release, p.pin, p.report) for p in sites}), 1)
            for word, p in zip(prefixes, sites):
                self.assertEqual(p.tick+p.travel, p.release)
                self.assertEqual(p.mouth-p.travel, p.pin)
                self.assertEqual(source(word, "0"), (p.index-12, (3, "")))
                self.assertEqual(source(word, "1"), (p.index, (3, "101")))

    def test_moving_band_and_arbitrary_replacements(self):
        self.assertEqual(moving_band(), (0x35670000, 0x35670003, 0x35670001))
        for d in range(6):
            for tails in product(range(4), repeat=d):
                for bit in (0, 1):
                    self.assertEqual(flight(bit, d, tails), bit)

    def test_malformed(self):
        with self.assertRaises(ValueError):
            place("10X")
        with self.assertRaises(ValueError):
            source("101", "01")
