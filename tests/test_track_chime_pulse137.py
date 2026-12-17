import unittest
from itertools import product

from research.track_chime.pulse137.track_chime_pulse137 import OFF, ON, PAYLOAD, replay, scale, sweep, tape, terminal


class Pulse137Tests(unittest.TestCase):
    def test_one_site(self):
        self.assertEqual([i for i, (a, b) in enumerate(zip(OFF, ON)) if a != b], [210])
        z = tape("0000")
        self.assertEqual(z.width, 143223981)
        for i in range(4):
            t = tape("0"*i+"1"+"0"*(3-i))
            self.assertEqual((t.later, t.width, len(t.prefix)), (z.later, z.width, len(z.prefix)))
            diff = [28+j for j, (x, y) in enumerate(zip(t.prefix, z.prefix)) if x != y]
            self.assertEqual(diff, [238+548*i])

    def test_sweep(self):
        for n in range(10):
            for v in product("01", repeat=n):
                u = "".join(v)
                xs = tuple(i for i, t in enumerate(u) if t == "1")
                for p in range(2):
                    w = u[::2] if not p else "".join(
                        "0" if i%2 == 0 else PAYLOAD if t == "1" else ""
                        for i, t in enumerate(u))
                    self.assertEqual(sweep(p, len(u), xs),
                                     (p ^ (len(u)%2), len(w),
                                      tuple(i for i, t in enumerate(w) if t == "1")))

    def test_all_subsets(self):
        arrivals = [811, 2682, 4533, 6422]
        for v in product("01", repeat=4):
            word = "".join(v)
            pos = word.find("1")
            self.assertEqual(terminal(word), pos >= 0)
            self.assertEqual(replay(word)[1], arrivals[pos] if pos >= 0 else None)

    def test_sentinel(self):
        for n in range(30):
            for k in {0, n//2, n}:
                t = tape("1"*k+"0"*(n-k))
                p, w, xs = sweep(*sweep(*t.sparse()))
                self.assertEqual((p, w), (0, 547*scale(n)+137*k))
                self.assertEqual([i for i in xs if not i%137], [274*scale(n)+137*k])

    def test_delay(self):
        self.assertEqual(replay("00000001")[1], 13937)
        self.assertIsNone(replay("")[1])


if __name__ == "__main__":
    unittest.main()
