"""Independent binary and high command checks for the original five rules."""

from itertools import product
import unittest

from research.bobbin.pops.bobbin_pops import (
    GROWING, TRANSIENT, Highs, Queue, cycle, states,
)


class RepeatedCommands(unittest.TestCase):
    def test_exact_orbit(self):
        q = Queue(0, "000000100000000")
        self.assertEqual(q.view(), Highs(0, (1,)))
        self.assertEqual(q.view().history(100), (1, 2) * 50)
        self.assertEqual(cycle(q.view(), 2), 10)
        self.assertNotEqual(q.after(10), q)
        self.assertEqual(q.after(15), q.after(25))

    def test_long_false_return(self):
        s = Queue(0, TRANSIENT).view()
        self.assertEqual(s, Highs(2, (2, 4, 0, 1)))
        self.assertEqual(s.history(15), (2, 4, 0, 1, 3, 4, 0) * 2 + (1,))
        self.assertIsNone(cycle(s, 7))

    def test_all_small_cuts(self):
        for width in range(7):
            for bits in product("01", repeat=width):
                for phase in range(5):
                    q = Queue(phase, "".join(bits))
                    s = q.view()
                    if q.bits:
                        active = q.bits[0] == "1"
                        self.assertEqual(q.step().view(), s.pop() if active else s)
                    u = s
                    for n in range(1, 6):
                        u = u.pop()
                        d = cycle(s, n)
                        self.assertEqual(d is not None, bool(s.digits) and u == s)
                        if d is None:
                            continue
                        self.assertLessEqual(n, d)
                        self.assertLessEqual(d, 5 * n)
                        a = q.after(width)
                        self.assertEqual(a.after(d), a)
                        for _ in range(d):
                            self.assertLessEqual(len(a.bits), 5 * (len(s.digits) + n))
                            a = a.step()

    def test_growth_bound(self):
        q = Queue(0, GROWING)
        self.assertEqual(q.view(), Highs(4, (1, 4)))
        seen = q.view().history(300)
        self.assertEqual(states(seen[:30]), 24)
        for k in (5, 10, 30, 100, 200, 300):
            self.assertLess(k, 2 + 3 * states(seen[:k]))
        for t in range(70):
            s = q.after(t).view()
            for n in range(1, 12):
                self.assertIsNone(cycle(s, n))

    def test_state_count(self):
        for size in range(1, 7):
            for w in product(range(3), repeat=size):
                least = min(j for j in range(1, size + 1) for i in range(j)
                            if w[i : i + size - j] == w[j:])
                self.assertEqual(states(w), least)

    def test_exhaustion(self):
        self.assertIsNone(cycle(Highs(2, (3,)), 1))
        self.assertIsNone(cycle(Highs(2, ()), 1))
        with self.assertRaises(ValueError):
            cycle(Highs(2, ()), 0)


if __name__ == "__main__":
    unittest.main()
