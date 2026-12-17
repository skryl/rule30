from collections import deque
from unittest import TestCase

from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import PHASES, sweep
from research.forward_loom_bobbin.ring.forward_loom_bobbin_ring import PORT, WIDTH, WRITER, follow, frame, rows, seed


def diff(x, y):
    return {i for i, (a, b) in enumerate(zip(x, y)) if a != b}


class TestRing(TestCase):
    def test_independence(self):
        left = diff(frame("00"), frame("10"))
        right = diff(frame("00"), frame("01"))
        self.assertEqual((len(left), len(right)), (2188, 722))
        self.assertFalse(left & right)
        self.assertEqual(left, diff(frame("01"), frame("11")))
        self.assertEqual(right, diff(frame("10"), frame("11")))
        self.assertEqual(len(seed("00011011")), 24760*4+7659)

    def test_recurrence(self):
        for bits in ("", "00", "00011011", "011011001100"):
            n = len(bits)//2
            q = deque(seed(bits))
            t = sweep(q, 0)
            self.assertEqual(t, 24760*n+7659)
            first = "".join(q)
            expected = "".join("1" if bits[i:i+2] == "00" else "0"
                               for i in range(0, len(bits), 2))
            for k in range(8):
                i = (k+1) % 4
                self.assertEqual(t % 5, PHASES[i])
                for j in range(n):
                    self.assertEqual((t+WIDTH*j+PORT[i]) % 5, 3)
                    self.assertEqual(q[WIDTH*j+WRITER[i]], "1")
                other = q.copy()
                r = follow(q, t, n, i)
                self.assertEqual(sweep(other, t), r.tick)
                self.assertEqual(other, q)
                t = r.tick
                self.assertEqual((r.selectors, r.renewed), (expected, expected))
                for j, (d, p) in enumerate(zip(r.arrivals, r.phases)):
                    self.assertEqual((q[d], q[d+1]), ("1", "0"))
                    self.assertEqual(p == 3, expected[j] == "1")
                    self.assertEqual(d == j*WIDTH+PORT[(i+1) % 4], p == 3)
                if k % 4 == 3:
                    self.assertEqual("".join(q), first)
                    self.assertEqual(t, 24760*n+7659+((k+1)//4)*(69940*n+30630))

    def test_interventions(self):
        q = deque(seed("110001"))
        t = sweep(q, 0)
        for i in (1, 2, 3, 0):
            other = q.copy()
            u = follow(q, t, 3, i)
            v = follow(other, t, 3, i, 1)
            self.assertEqual(len(other)+1, len(q))
            self.assertEqual(v.tick, u.tick)
            self.assertEqual(v.arrivals[0], u.arrivals[0])
            self.assertEqual(v.arrivals[1:], tuple(d-1 for d in u.arrivals[1:]))
            self.assertEqual((u.phases[1], v.phases[1]), (3, 2))
            d = u.arrivals[1]
            self.assertEqual((q[d], other[d-1], other[d]), ("1", "1", "0"))
            self.assertEqual((u.renewed[1], v.renewed[1]), ("1", "0"))
            t = u.tick

    def test_example(self):
        r = list(rows("00011011"))
        self.assertEqual([row.tick for row in r], [184337, 261950, 339490, 417089])
        self.assertEqual(r[0].arrivals, (7931, 25455, 42928, 60407))
        self.assertEqual(r[0].phases, (3, 2, 0, 4))

    def test_errors(self):
        for bits in ("010", "1Z"):
            with self.assertRaises(ValueError):
                seed(bits)
        for args in (("01", 1, 0), ("00", 0, 0), ("00", 1, 1), ("01", -1)):
            with self.assertRaises(ValueError):
                list(rows(*args))
