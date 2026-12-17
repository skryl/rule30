import unittest
from itertools import product

from research.double_tape.cascade import double_tape_cascade as c
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


class Cascade(unittest.TestCase):
    def test_one_digit_cones(self):
        for d, q, tail in product(range(4), range(2), range(32)):
            r = c.command(d, q, tail=tail)
            self.assertEqual(r, c.Scan(d, (d-q) % 4, (q, int(q and d == 0))))

    def test_all_four_digits(self):
        for b, q in product(range(256), range(2)):
            r = c.command(b, q, 4, tail=0xACE)
            self.assertEqual((r.before, r.after), (b, (b-q) % 256))
            self.assertEqual(r.signals, tuple(int(q and b % (4**i) == 0) for i in range(5)))

    def test_long_live_chain(self):
        k = 64
        b = 4**57
        r = c.machine(5, 0, b, k).opening()
        self.assertEqual((r.before, r.after), (b, b-1))
        self.assertEqual(r.signals, (1,)*58+(0,)*7)
        wait = c.machine(5, 10**80, b, k)
        self.assertEqual(wait.opening(), c.Scan(b, b, (0,)*65))
        self.assertEqual(wait.body, c.machine(0, 0, b, k).body)
        self.assertEqual((wait[wait.left], wait[wait.endpoint]), (0, 0))

    def test_later_borrow_override(self):
        k = 12
        for i in range(k):
            r = c.command(0, 0, k, force=(i, 1))
            self.assertEqual(r.after, 4**k-4**i)
            self.assertEqual(r.signals, (0,)*i+(1,)*(k+1-i))
            cancel = c.command(0, 1, k, force=(i, 0))
            self.assertEqual(cancel.after, 4**i-1)
            self.assertEqual(cancel.signals, (1,)*i+(0,)*(k+1-i))

    def test_absolute_cells(self):
        k = 8
        for n, b in product(range(2), (0, 4**5, 65535)):
            board = c.machine(0, n, b, k)
            row = Row("".join(str(board[j]) for j in range(board.low, board.origin+209)),
                      start=board.low)
            o = board.origin
            points = [(1+8*i, o+201-8*i, 1) for i in range(k+1)]
            actual = sample(row, points, "python")[1]
            self.assertEqual(tuple(map(int, actual)), board.opening().signals)
            self.assertEqual(actual[-1], str(int(n == 0 and b == 0)))
            if b == n == 0:
                edit = sample(row, points, "python", flip=points[3][:2])[1]
                self.assertEqual(edit, ["1"]*4+["0"]*(k-3))

    def test_seed_and_timing(self):
        self.assertEqual([c.machine(0, 0, i).body+(1 << 16) for i in range(4)],
                         [125981, 126061, 125973, 126051])
        for b in (0, 1, 3, 4, 15, 255, 10**100):
            k = len(c.digits(b))
            self.assertGreater(4**k, b)
            self.assertTrue(k == 1 or 4**(k-1) <= b)
            self.assertLessEqual(c.scale(k), 128*max(1, b)**6)

    @unittest.skipUnless(EXE.is_file(), "requires orbit_fast for the full light cone")
    def test_full_positive_transition(self):
        self.assertEqual(c.full(0, 1, 0), [c.Scan(0, 0, (0, 0)), c.Scan(0, 3, (1, 1))])

    def test_empty_and_bounds(self):
        self.assertEqual(c.command(0, 1, 0), c.Scan(0, 0, (1,)))
        with self.assertRaises(ValueError):
            c.machine(0, 0, 4, 1)
        with self.assertRaises(ValueError):
            c.machine(3, 0, 0, spacing=2)
        with self.assertRaises(ValueError):
            c.command(0, 2, 1)


if __name__ == "__main__":
    unittest.main()
