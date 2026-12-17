import unittest
from itertools import product

from research.general.orbits.orbits import sample
from research.penta.shade.penta_shade import MATCH, Q, audit, dates, fit, install, rep
from research.general.rule30.rule30 import Program


class ShadeTest(unittest.TestCase):
    def test_initialization(self):
        for w in ("1", "10", "01", "001"):
            for z in ("", "0", "1"):
                _, row = install(w, z)
                self.assertEqual(row.start, -2*(Q.P * 3 * rep(len(w + z)) + 1))
                self.assertEqual(row.start + len(row.data), len(Q.header))
                self.assertEqual((row.left, row.right), ("0", "0"))
                self.assertLessEqual(fit(w, z), 3 * rep(len(w + z)))
        for w, z in (("", "1"), ("0X", ""), ("11", "0X")):
            with self.assertRaises(ValueError):
                fit(w, z)

    def test_all_choices(self):
        for w in ("10", "01"):
            spots = set()
            choices = set()
            for a, b in product("01", repeat=2):
                _, events = audit(w, a+b, MATCH, 4)
                choices.add(tuple(y.pick for y in events[2:]))
                x = events[3]
                spots.add((x.head.tick, x.head.site))
                self.assertEqual(x.head.bit, int(w[-1]))
            self.assertEqual(choices, set(product((0, 1), repeat=2)))
            self.assertEqual(spots, {(131072, 131033), (98304, 98265)})

    def test_calendar(self):
        for rule in ("0", "1"):
            for pad in ("0", "1"):
                _, events = audit("1", pad, Program((rule,)), 2)
                x = events[-1]
                a, b = dates(1, 1)
                self.assertLess(x.head.tick, Q.P*a)
                self.assertLess(a, b)
                self.assertLess(b, dates(1, 2)[0])
                _, row = install("1", pad)
                _, bits = sample(row, [(Q.P*u, Q.P*u-Q.distance(4), 1) for u in (a, b)])
                self.assertEqual(bits[x.pick], rule)
                self.assertNotEqual(*bits)

    def test_termination_and_pad_expiry(self):
        _, events = audit("01", "", MATCH, 4)
        self.assertEqual([y.head.bit for y in events], [0, 1, 0, 1])
        _, events = audit("10", "", MATCH, 5)
        self.assertEqual(len(events), 4)
        _, events = audit("0", "1", MATCH, 3)
        self.assertEqual(len(events), 1)
