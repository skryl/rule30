from itertools import product
import unittest

from research.queue_dial.tempo.queue_dial_tempo import calendar, replay, source, stamp


class Tempo(unittest.TestCase):
    def test_injective(self):
        words = ["".join(w) for n in range(10) for w in product("01", repeat=n)]
        words += [b+"0"*i for i in range(45, 51) for b in "01"]
        times = [stamp(k, w) for k in range(7) for w in words]
        self.assertEqual(len(set(times)), len(times))

    def test_additive(self):
        for m in range(5):
            dates = [calendar(source(m, a, b))[1] for a, b in product("01", repeat=2)]
            self.assertEqual(dates[0]+dates[3], dates[1]+dates[2])
            self.assertEqual(len(set(dates)), 4)

    def test_commands(self):
        for m, a, b, pad in product((0, 2), "01", "01", "01"):
            _, j, n, z, event, other = replay(m, a, b, pad)
            self.assertEqual(j, (680 << m)+566)
            if a != b:
                self.assertEqual((n, z, event, other), (10, 1024, 43, None))
            else:
                expected = (54, 18032008010138627) if a == "0" else (42, 4415361123331)
                self.assertEqual((n, z), expected)
                self.assertEqual((event, other), (None, 43))
