import itertools
import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.balances.watch_head_balances import Counts, PERIOD, decode, extend, replay, seed


def cases():
    return itertools.product((0, 1), repeat=5)


class Balances(unittest.TestCase):
    def test_driver_and_operations(self):
        for a, b, q, u, w in cases():
            initial = Counts(2+a, 4+b, q, 0, u, w)
            _, log = replay(initial, 8)
            for x, y in zip(log, log[1:]):
                self.assertEqual((y.a, y.b), (x.a+1-x.q, x.b+x.q))
                self.assertEqual(y.q, 1-x.q)
                self.assertEqual(x.bits[1+y.q], y.bits[1+y.q])
                self.assertNotEqual(x.bits[1+x.q], y.bits[1+x.q])
            self.assertEqual(log[-1], Counts(6+a, 8+b, q, 0, u, w))
            self.assertEqual(log[4].w, w ^ (1 ^ q ^ a ^ b))
            if not q:
                self.assertEqual(log[3].u ^ log[2].u, int(log[1].a % 2 == log[2].b % 2))

    def test_all_one_site_redirects(self):
        for a, b, q, u, w in cases():
            s = Counts(a, b, q, 0, u, w)
            _, log = replay(s, 4, flip=True)
            self.assertEqual((log[0].a, log[0].b, log[0].u), (a, b, u))
            self.assertEqual(log[0].q, 1-q)
            self.assertEqual((log[1].a, log[1].b), (a+q, b+1-q))
            self.assertEqual((log[2].a, log[2].b), (a+1, b+1))

    def test_arbitrary_interior(self):
        st = Counts(5, 1, 1, 1, 1)
        x = seed(st)
        gap = len(x.data)-24
        y = Row("1"+("1100101"*(gap//7+1))[:gap]+x.data[-23:], x.start)
        self.assertEqual(decode(y), st)
        replay(st, 4, row=y, lead=False)

    def test_independent_changes(self):
        for q, half in itertools.product((0, 1), repeat=2):
            st = Counts(1, 0, q, half, 1, 0)
            x = seed(st)
            a = extend(x, 1)
            self.assertEqual([i for i in range(a.start, st.right+6) if x[i] != a[i]],
                             [st.left-1024, st.right-14])
            b = extend(x, db=3)
            self.assertEqual(b.data[:len(x.data)], x.data)
            for da, db in ((1, 0), (0, 3), (2, 1), (3, 2)):
                y = extend(x, da, db)
                new = Counts(1+da, db, q, half, 1, 0)
                self.assertEqual(decode(y), new)
                replay(new, 3, lead=False, row=y)

    def test_comparison_after_changes(self):
        st = Counts(3, 3)
        x = seed(st)
        for a, b in itertools.product((0, 1), repeat=2):
            row = extend(x, a, b)
            _, log = replay(decode(row), 3, lead=False, row=row)
            self.assertEqual(log[3].u ^ log[2].u, 1 ^ a ^ b)

    def test_decoding_and_positions(self):
        for q, half in itertools.product((0, 1), repeat=2):
            for a, b in ((0, 0), (0, 1), (1, 3), (11, 8)):
                st = Counts(a, b, q, half)
                y = seed(st)
                self.assertEqual(decode(Row("000"+y.data+"00", y.start-3)), st)
                self.assertEqual(st.step().left, st.left-PERIOD)
                self.assertEqual(st.step().right, st.right+PERIOD)
                replay(st, 2)

    def test_fixed_cell_edits(self):
        st = Counts(2, 5)
        row = seed(st)
        j = st.right-13
        windows = [(PERIOD, st.left-PERIOD, len(row.data)+2*PERIOD)]
        _, (edited,) = sample(row, windows, flip=(0, j))
        new = decode(Row(edited, st.left-PERIOD))
        self.assertEqual((new.a, new.b), (2, 6))

    def test_python(self):
        _, log = replay(Counts(1, 1), 2, backend="python", flip=True)
        self.assertEqual((log[1].a, log[1].b), (1, 2))

    def test_many_operations(self):
        _, log = replay(Counts(17, 26), 64)
        self.assertEqual(log[-1], Counts(49, 58))

    def test_errors(self):
        for args in ((1, -1), (0, 1, 3), (1, 2, 1, 2)):
            with self.assertRaises(ValueError):
                Counts(*args)
        with self.assertRaises(ValueError):
            decode(Row("0"))
        with self.assertRaises(ValueError):
            decode(Row("001"))
        with self.assertRaises(ValueError):
            replay(Counts(0, 1, half=1), flip=True)
        with self.assertRaises(ValueError):
            extend(seed(Counts(0, 0)), -1)
