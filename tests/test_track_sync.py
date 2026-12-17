import unittest
from itertools import product

from research.track.sync import track_sync as sync


class SyncTests(unittest.TestCase):
    def test_all_small_words(self):
        for h in range(2):
            alarms = 0
            for u in product("01", repeat=5 << h):
                if u[0] == u[4 << h] == "0":
                    k, b, d = sync.check("".join(u))
                    self.assertEqual(k, (200 << h)-20)
                    self.assertEqual(str(b), u[2 << h])
                    self.assertEqual(d % 2, 1)
                    alarms += 1-b
            self.assertEqual(alarms, 1 << ((5 << h)-3))

    def test_calendar(self):
        for h, bits in enumerate((20236, 1258800)):
            expected = sync.calendar(h) << (96+(5 << h))
            self.assertEqual(expected.bit_length(), bits)
            for b in "01":
                k, pin, factor, date = sync.synchronized("0"*(2 << h)+b+"0"*((3 << h)-1))
                self.assertEqual((3*k+1, pin), ((600 << h)-59, int(b)))
                self.assertEqual(factor % 2, 1)
                self.assertEqual(date, expected)

    def test_larger(self):
        for h in range(2, 7):
            for b in "01":
                w = list("1"*(5 << h))
                w[0] = w[4 << h] = "0"
                w[2 << h] = b
                self.assertEqual(sync.check("".join(w))[:2], ((200 << h)-20, int(b)))
        for w in ("", "0", "000", "10000", "00001"):
            with self.assertRaises(ValueError):
                sync.check(w)

    @unittest.skipUnless(sync.EXE.is_file(), "make orbit_fast")
    def test_physical(self):
        for engine in ("auto", "scalar"):
            trials = list(sync.fixture(engine))
            self.assertEqual(len(trials), 4)
            for w, d, f, trace in trials:
                self.assertEqual(d*f, 99)
                self.assertEqual(f, 11 if w[0] == "1" else 9)
                self.assertEqual(trace[1:], (19587, 19613, 19839) if w[1] == "1" else (None,)*3)


if __name__ == "__main__":
    unittest.main()
