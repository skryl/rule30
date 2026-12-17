import unittest
from itertools import product

from research.flare.forest.flare_forest import allot, encode, mask, positions, replay, restore, sample, source
from research.general.rule30.rule30 import words

GROW = ("", "0101")


class Forest(unittest.TestCase):
    def test_graph_against_queue(self):
        for period, blocks in [(1, ("", "0", "1", "11")), (2, ("", "00", "01", "10", "11")),
                               (3, ("", "000", "100", "011"))]:
            for rules in product(blocks, repeat=period):
                for w in words(4):
                    active = mask(rules, len(w))
                    survives = any(b == "1" and active[i % period] for i, b in enumerate(w))
                    stop, _ = source(rules, w, allot(rules, len(w)))
                    self.assertEqual(stop is None, survives, (rules, w))

    def test_independent_literals(self):
        for rules in (("", "01"), ("10", ""), GROW, ("", "", "100")):
            for n in range(1, 5):
                low = encode(rules, "0"*n)
                sites = positions(rules, n)
                self.assertEqual(len(set(sites)), n)
                self.assertEqual(len(low.data), 286*allot(rules, n)+2*n+23)
                for i, x in enumerate(sites):
                    high = encode(rules, "0"*i+"1"+"0"*(n-i-1))
                    self.assertEqual((low[x], high[x]), (0, 1))
                    self.assertEqual(low.data[:x-21], high.data[:x-21])
                    self.assertEqual(low.data[x-20:], high.data[x-20:])

    def test_growth_and_drain(self):
        for i in range(100):
            self.assertEqual(source(GROW, "01", 2*i), (None, "01"*(i+1)))
        self.assertEqual(replay(GROW, "01")[1:], (None, (None, None)))
        self.assertEqual(replay(GROW, "010")[1:], (7, (36075, 36076)))

    def test_physical(self):
        for rules in (("",), ("1",), ("", "01")):
            for word in words(3):
                replay(rules, word)
        self.assertEqual(replay(("",), "11")[1:], replay(("",), "11", "python")[1:])

    def test_recover(self):
        for rules in (("1",), ("", "01")):
            for word in words(3):
                row = encode(rules, word)
                for t in (0, 1, 11, 28):
                    q = row.start+len(row.data)-1+t
                    _, (strip,) = sample(row, [(t, row.start+t, len(row.data))])
                    self.assertEqual(restore(rules, q, strip), (word, t))

    def test_reject(self):
        for bad in ((), ("0", "01"), ("", "2"), ("1", "", "")):
            with self.assertRaises(ValueError):
                encode(bad, "10")
        with self.assertRaises(ValueError):
            restore(GROW, 700, "101")
