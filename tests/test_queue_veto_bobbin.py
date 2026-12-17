import unittest
from itertools import product

from research.queue_veto.bobbin.queue_veto_bobbin import TABLE, records, replay, short_route


class BobbinTests(unittest.TestCase):
    def test_commands(self):
        self.assertEqual(len(TABLE), 21)
        for n in range(5):
            dates = {replay("".join(bits)) for bits in product("01", repeat=n)}
            self.assertEqual(len(dates), 1 << n)

    def test_shortened_receiver(self):
        for w in ("", "0", "1", "01", "11"):
            _, report = short_route(w)
            self.assertEqual(report is None, bool(w.count("1") % 2))

    def test_literal_input(self):
        for n in range(1, 5):
            start = records("0"*n)
            seen = set()
            for j in range(n):
                alt = records("0"*j+"1"+"0"*(n-j-1))
                changed = {i for i, x in enumerate(alt) if x != start[i]}
                self.assertEqual(len(changed), 12)
                self.assertTrue(changed.isdisjoint(seen))
                seen.update(changed)
