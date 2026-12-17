import itertools
import unittest

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import (
    State, code, count, dates, generations, lag, load, pop, raw, scan, send, steer,
)


def words(n):
    for m in range(n+1):
        yield from map(''.join, itertools.product('01', repeat=m))


class BobbinFifoTests(unittest.TestCase):
    def test_quotient(self):
        for word in words(7):
            state = scan(0, word)
            for _, _, current in generations(word, 8):
                self.assertEqual(current, state)
                expected = send(*state)
                for _ in state.ones:
                    state = pop(state)
                self.assertEqual(state, expected)

    def test_all_states(self):
        for n in range(4):
            for write, *tape in itertools.product(range(5), repeat=n+1):
                s = State(write, tuple(tape))
                u = steer(*s)
                self.assertLessEqual(len(u), 5*n+4)
                self.assertEqual(count(u), s)
                t, _, actual = list(generations(load(u), 2))[-1]
                self.assertEqual((t, actual), (10*len(u)+1, s))

    def test_compile(self):
        for w in words(7):
            u = code(w)
            self.assertEqual(count(u), scan(0, w))
            d = lag(w)
            x, y = raw(w, 128), raw(load(u), d+128)
            self.assertTrue(all(y[:d+len(w)]))
            self.assertEqual(x[len(w):], y[d+len(w):])
            t = 10*len(u)+5
            for i, b in enumerate(w):
                self.assertEqual(t % 5, i % 5)
                self.assertEqual(y[t][0], b)
                t += 1 + 5*int(b)
            self.assertEqual(t, d+len(w))

    def test_growth(self):
        for u in words(6):
            for m, (_, _, state) in enumerate(list(generations(load(u, 4), 18))[::3]):
                cells = tuple(r for b in u for r in ((1,) if b == '0' else (1,)*m+(2,)))
                self.assertEqual(state, State(4, cells))

    def test_unary(self):
        targets = dates(24)
        runs = raw(load('1', 4), targets[-1])
        self.assertEqual([t for t, w in enumerate(runs) if t % 5 == 2 and w[0] == '1'],
                         targets)
        copy = raw(load('1000'), targets[-1]+40)
        self.assertEqual(runs[9:], copy[49:])
