import unittest
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET
from research.watch_head_canal.meter_thirteen.watch_head_canal_meter_thirteen import inspect
from research.watch_head_canal.poll.watch_head_canal_poll import SITES, encode, expected, replay

TRIPLES = tuple("".join(x) for x in product("01", repeat=3))


class PollTest(unittest.TestCase):
    def test_untouched(self):
        blank = encode("")
        self.assertEqual([blank[i] for i in SITES], [1, 1, 0])
        for text in ("", "000", "0", "1", "01", "000110", "01110100"):
            row = encode(text)
            flips = [i for i in range(-550, 2240) if row[i] != blank[i]]
            self.assertEqual(flips, [533*(i//3)+SITES[i%3]
                                     for i, bit in enumerate(text) if bit == "1"])
            self.assertEqual((blank.left, blank.right), (row.left, row.right))
        with self.assertRaises(ValueError):
            encode("110,011")

    def test_raw_pulse(self):
        for word in TRIPLES:
            row = encode(word)
            _, raw = sample(row, [(156, 0, 17), (285, -41, 17), (414, -82, 17)])
            on = word.count("1") >= 2
            self.assertEqual([r[:2] == "01" for r in raw], [on]*3)
            if on:
                self.assertEqual([int(r[1:][::-1], 2) for r in raw],
                                 [0x3A7B if word == "011" else PACKET, PACKET, PACKET])
            short = replay(word, 350, "python")
            self.assertEqual(short.remote, 217 if on else None)
            self.assertEqual(short.contact, 156 if on else None)
            self.assertEqual(short.empty, 176 if on else None)

    def test_priority(self):
        for a, b in product(TRIPLES, repeat=2):
            result = replay(a+b)
            first = a if a != "000" else b
            alarm = (217 if a != "000" else 1894) if first.count("1") >= 2 else None
            self.assertEqual(result.remote, alarm, a+b)
        self.assertEqual(replay("000"*5+"101111").empty, 8561)
        self.assertEqual(replay("000"*3+"001111").empty, None)
        self.assertEqual(replay("").empty, None)
        self.assertEqual(replay("11").empty, 176)

    def test_eastern_margin(self):
        for word in TRIPLES[1:]:
            base = encode(word)
            for tail in ("0", "1", "00110101111"):
                row = Row(base.data[:288], 1, base.left, tail)
                report = inspect(row, 450)
                self.assertEqual(report.contact, expected(word))
                self.assertEqual(report.remote, 217 if word.count("1") > 1 else None)
