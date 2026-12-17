from unittest import TestCase

from research.compass.ring_peak import compass_ring_peak as p
from research.general.rule30.rule30 import words


class TestCompassRingPeak(TestCase):
    def test_lookup(self):
        pairs = set()
        for word in words(6):
            colors = [c for _, c in p.arithmetic(word, 16)]
            pairs.update(zip(colors, colors[1:]))
        self.assertTrue(p.PAIRS.keys() <= pairs)
        for a, b in pairs:
            symbol = ""
            if (b-a) % 13 in (1, 3, 9):
                if a in (8, 11, 7):
                    symbol = "0"
                if a in (10, 4, 12):
                    symbol = "1"
                if a == 0:
                    symbol = "$"
            self.assertEqual(p.PAIRS.get((a, b), ("",))[0], symbol)

    def test_suffixes_and_alarms(self):
        self.assertEqual(p.check(9), sum((i+1)*2**i for i in range(10)))

    def test_physical(self):
        for w in words(2):
            events = p.replay(w)[1]
            self.assertEqual("".join(e.bit for e in events), w+"$")
            self.assertEqual(events[-1].alarm, w in ("10", "11"))

    def test_colours_only(self):
        # Replacing every time tag preserves the entire decision stream.
        records = list(p.arithmetic("0111001", 20))
        actual = list(p.read((None, c) for _, c in records))
        self.assertEqual([(e.bit, e.slot, e.alarm) for e in actual],
                         [(e.bit, e.slot, e.alarm) for e in p.expected("0111001")])

    def test_spurious_zero(self):
        records = list(p.arithmetic("11"))
        self.assertIn((3, 0), records)
        self.assertIn((55, 0), records)
        self.assertEqual([e.second for e in p.read(records) if e.bit == "$"], [311])

    def test_raw_strip(self):
        with self.assertRaises(ValueError):
            next(p.physical(0, 2))
        with self.assertRaises(ValueError):
            next(p.physical(0, 80))
