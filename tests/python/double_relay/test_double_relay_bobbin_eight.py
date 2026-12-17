"""Verify direct command tapes, expansion, parity coding and first exhaustion."""
import itertools
import unittest

from research.double_relay.bobbin_eight.double_relay_bobbin_eight import (
    GROW, COLLATZ, DRAIN, P, Table, choose, replay, reroute,
)


class Eight(unittest.TestCase):
    def test_family(self):
        for abc in itertools.product(range(4), repeat=3):
            table = Table(*abc)
            self.assertEqual(len(table.program.rules), 8)
            self.assertEqual(list(replay(0, 3, table)), [])
            for n in range(1, 10):
                step, = replay(n, 1, table)
                self.assertEqual(step.reached, 16*n)
                self.assertEqual(step.bit, str(n % 2))
                self.assertEqual(step.result, table.step(n))

    def test_signatures(self):
        for k in range(9):
            seeds = set()
            for seq in itertools.product("01", repeat=k):
                n = choose("".join(seq))
                seeds.add(n)
                for bit in seq:
                    self.assertEqual(str(n % 2), bit)
                    n = (3*n+1)//2
            self.assertEqual(seeds, set(range(1, 2**k+1)))
        for seq in ("00111", "10101", "11100", "00000"):
            rows = list(replay(choose(seq), len(seq)))
            self.assertEqual("".join(r.bit for r in rows), seq)
            for a, b in zip(rows, rows[1:]):
                self.assertLess(a.pin, a.read_at)
                self.assertLess(a.read_at, b.pin)
                self.assertEqual(a.read_at, a.reached+24*(a.n//2))
                self.assertEqual(a.result, b.n)

    def test_control(self):
        for m in range(40):
            for d in "01":
                lo, hi = (reroute(m, b, d) for b in "01")
                self.assertEqual(lo, P*(3*m))
                self.assertEqual(hi, lo+P*2)
                self.assertEqual(GROW.step(3*m+2)-GROW.step(3*m), 3)

    def test_collatz(self):
        rows = list(replay(7, 13, COLLATZ))
        self.assertEqual([a.result for a in rows],
                         [11, 17, 26, 13, 20, 10, 5, 8, 4, 2, 1, 2, 1])

    def test_first_empty(self):
        for n in range(1, 70):
            rows = list(replay(n, 8, DRAIN))
            if n & (n-1):
                self.assertGreater(rows[-1].result, 0)
                self.assertEqual(len(rows), 8)
            else:
                self.assertEqual(rows[-1].result, 0)
                self.assertEqual(rows[-1].reached, 32*n-16)

    def test_bad_arguments(self):
        self.assertRaises(ValueError, Table, 2, -1, 1)
        self.assertRaises(ValueError, list, replay(-1, 3))
        self.assertRaises(ValueError, list, replay(1, -3))
        self.assertRaises(ValueError, choose, "1012")
        self.assertRaises(ValueError, reroute, -1, "1", "0")


if __name__ == "__main__":
    unittest.main()
