import unittest
from itertools import product

from research.queue_dial.range.queue_dial_range import Plan, check, place, price
from research.queue_dial.train.queue_dial_train import age


class DialRangeTest(unittest.TestCase):
    def test_price(self):
        for r in range(300):
            self.assertEqual(price(r), age(0, "10"*(r+1)))
            self.assertGreater(price(r+1), 2*price(r))

    def test_shared_dates(self):
        plan = Plan.wide(289)
        seen = set()
        for n in range(10):
            for xs in map("".join, product("01", repeat=n)):
                c = check(plan, xs)
                self.assertEqual(c.wait+c.initial, plan.date)
                self.assertEqual(c.report+c.initial, 130*plan.date+935)
                self.assertEqual(c.pin, 41*(plan.date+7)+6)
                seen.add(c.report)
        self.assertEqual(len(seen), 1023)
        for r in range(290):
            self.assertEqual(plan.budget % price(r), 0)
        for x in ("0"*289, "1"*289, "10"*144+"1"):
            self.assertEqual(check(plan, x).initial % 13, 0)

    def test_fixed_weight(self):
        plan = Plan(295, price(145))
        cases = [check(plan, x) for x in ("10"*145, "01"*145, "1"*145)]
        self.assertEqual(cases[0].period, cases[1].period)
        self.assertEqual(cases[0].period, 26 << 10)
        self.assertNotEqual(cases[0].wait, cases[1].wait)
        self.assertEqual(cases[2].period, 26 << 300)

    def test_invalid(self):
        for w, b in ((288, 1), (289, -1), (300, 4)):
            with self.assertRaises(ValueError):
                Plan(w, b)
        for xs in ("2", "1", "0"*290):
            with self.assertRaises(ValueError):
                place(Plan(289, 13), xs)
