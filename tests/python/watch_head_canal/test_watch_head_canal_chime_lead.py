import unittest
from itertools import product

from research.watch_head_canal.chime_lead.watch_head_canal_chime_lead import look, run


class LeadTests(unittest.TestCase):
    def test_windows(self):
        self.assertEqual(look(True)["110001"], 0)
        self.assertEqual(look(False)["100000"], 0)
        self.assertEqual(look(True)["000110"], 41)

    def test_formula(self):
        alarms = set()
        for n in range(4):
            for xs in product("012", repeat=n):
                dark = run(xs, False)
                light = run(xs, True)
                self.assertEqual(dark[:4], light[:4])
                self.assertEqual(dark[-2:], (None, None))
                self.assertEqual(light[0], 12*n+12)
                self.assertNotIn(light[-1], alarms)
                alarms.add(light[-1])


if __name__ == "__main__":
    unittest.main()
