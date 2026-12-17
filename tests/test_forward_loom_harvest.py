import unittest
from itertools import product

from research.forward_loom.harvest.forward_loom_harvest import Report, TERMINAL, replay, script, source


class HarvestTests(unittest.TestCase):
    def test_outcomes(self):
        self.assertEqual(replay("111"), Report(4, 3, 41, 296, (284, 292)))
        self.assertEqual(replay("110"), Report(3, None, None, None, ()))
        self.assertEqual(replay("01"), Report(1, 2, 25, 184, ()))
        self.assertEqual(replay(""), Report(1, 3, 17, 134, (122, 130)))

    def test_common_trial(self):
        self.assertEqual(len(TERMINAL), 54)
        for k in (0, 1, 3, 8):
            w = "1"*k
            x, u = script(w+"0")
            y, v = script(w+"1")
            self.assertEqual(x, y)
            self.assertEqual(u[:-162], v[:-162])
            self.assertEqual(u[-108:], v[-108:])
            self.assertEqual(len(u), 54*(k+5))
            self.assertEqual(replay(w+"1").command, 8*k+25)
            self.assertEqual(replay(w+"1").alarm, 54*k+188)
            self.assertIsNone(replay(w+"0").alarm)

    def test_older_pending(self):
        records, third = source("1"*12, 3)
        self.assertEqual(records[1].packet, "0001")
        self.assertTrue(all(r.packet == "0001" for r in records[2:]))
        self.assertEqual(third[0].head, records[1].packet)
        self.assertEqual(third[0].packet, "11")

    def test_suffix(self):
        for n in range(5):
            for bits in product("01", repeat=n):
                w = "".join(bits)
                self.assertEqual(replay(w), replay(w, upper=(1 << 620)-1))


if __name__ == "__main__":
    unittest.main()
