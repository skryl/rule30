import unittest
from itertools import product

from research.watch_head_canal.meter_thirteen_cycle.watch_head_canal_meter_thirteen_cycle import CONTACTS, PAIRS, PROGRAM, RHYTHM, replay, time


class ThirteenCycleTests(unittest.TestCase):
    def test_sources(self):
        self.assertEqual([time(i) for i in range(15)],
                         [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 20, 21, 26, 33, 34])
        for pair, right in product(PAIRS, ("0", "1", "110110001")):
            result = replay(pair, right=right, laps=5)
            self.assertEqual(result.edits, ())
            self.assertEqual(result.tapes, tuple(w for _, w in PROGRAM.states(pair+"1", 23)))
            if pair == "11":
                self.assertEqual(result.alarm, 21)
                self.assertEqual(result.tapes[-4:], ("01", "1", "0", ""))
                self.assertEqual(result.rhythm[-4:], "1001")
            else:
                self.assertIsNone(result.alarm)
                self.assertEqual(result.tapes[8:], ("1", "01", "1")*5+("1",))
                self.assertEqual(result.rhythm, RHYTHM*5+RHYTHM[:9])

    def test_assignments(self):
        for p, q, r in product(PAIRS, repeat=3):
            with self.subTest(p=p, q=q, r=r):
                result = replay(p, first=q, writes=r, right="110110001")
                self.assertEqual(result.tapes[0], p+"1")
                self.assertEqual(result.tapes[1], list(PROGRAM.states(q+"1", 1))[1][1])
                self.assertEqual(result.tapes[2:], tuple(w for _, w in PROGRAM.states(r+"1", 17))[2:])
                self.assertEqual(result.alarm, 21 if r == "11" else None)

    def test_any_lap(self):
        for p, j, site in product(("00", "01", "10"), (0, 3, 27, 199), CONTACTS):
            with self.subTest(p=p, j=j, site=site):
                result = replay(p, stop=j, site=site, right="101001")
                offset = CONTACTS.index(site)
                self.assertEqual(result.edits, ((13*j+(8, 13, 20)[offset], site),))
                self.assertEqual(result.tapes[8+3*j+offset:], ("01", "1", "0", "")[offset:])
                self.assertEqual(result.alarm, 13*j+21)
                self.assertEqual(result.rhythm[:-1], RHYTHM*(j+1)+RHYTHM[:8])

    def test_backends(self):
        for args in ({"data": "11"}, {"data": "00", "stop": 10, "site": -2},
                     {"data": "11", "first": "10", "writes": "01"}):
            fast = replay(**args)
            slow = replay(**args, backend="python")
            self.assertEqual(fast.rhythm, slow.rhythm)
            self.assertEqual(fast.tapes, slow.tapes)

    def test_rejects_invalid_comparisons(self):
        for options in ({"stop": 0}, {"data": "01", "stop": -1},
                        {"laps": 0}, {"first": "001"}, {"site": 4}):
            with self.assertRaises(ValueError):
                replay(**options)


if __name__ == "__main__":
    unittest.main()
