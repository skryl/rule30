"""Stationary gate on the raw Quick Stop orbits."""
import unittest

from research.general.lamp_stop import station


class TestStation(unittest.TestCase):
    def test_raw_queue(self):
        for word, tick, triple, changed in (
            ("1", 648, "111", ("010", "100")),
            ("0001", 1319, "101", ("010", "100")),
            ("0100", 1110, "101", ("010", "010")),
        ):
            with self.subTest(word=word):
                result = station.source(word)
                self.assertEqual((result.report, result.triples[-1], result.upstream),
                                 (tick, triple, changed))
                self.assertEqual(result.outputs, "1"*((tick-32)//11-3)+"0")

    def test_both_inputs(self):
        result = station.replay(station.install(), 124, backend="python")
        self.assertEqual([result.triples[i-3] for i in (3, 4, 63, 123)],
                         ["010", "100", "011", "111"])
        self.assertEqual(result.report, 1385)

    def test_thousand(self):
        row = station.install(station.board().initial(66))
        result = station.replay(row, 1007)
        self.assertEqual(result.report, 11098)
        self.assertEqual(result.outputs, "1"*1003+"0")
        self.assertEqual(set(result.triples), {"010", "100", "011", "101"})

    def test_neutral(self):
        result = station.replay(station.install(0x1AAA5A8E), 128)
        self.assertIsNone(result.report)
        self.assertEqual(result.outputs, "1"*125)
        self.assertEqual(set(result.triples), {"010", "100"})

    def test_startup(self):
        with self.assertRaises(ValueError):
            station.replay(station.install(), 3)
        with self.assertRaises(ValueError):
            station.replay(station.install(station.ARMED | (39 << 20)), 4)
