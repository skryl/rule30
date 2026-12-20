"""Checks for the unbounded population and its one reusable carry digit."""
from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_carry import (
    Carry, MARK, PATHS, POLICIES, START, data, execute, replay,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


def through(word, path):
    reply, tape = '', tuple(map(int, word))
    for p in path:
        q, tape = send(int(p), tape)
        reply += str(q)
    return reply, ''.join(map(str, tape))


def drains(q, u):
    for _ in range(44):
        if not u:
            return True
        if ((q == 0 and max(u) <= 2) or (q == 4 and 3 not in u)
                or (q == 1 and set(u) == {2})):
            return False
        q, u = send(q, u)
    raise AssertionError('uncertified policy')


class CarryTests(unittest.TestCase):
    def test_paths(self):
        for op, (p, q) in PATHS.items():
            self.assertEqual(through('1', p), (p, '1'))
            for n, b in product((0, 1, 13, 137), range(2)):
                y, tape = through(data(n, b), p)
                gift = MARK[int(op)] if op in '01' else ''
                self.assertEqual((y, tape+gift), (q, data(*execute(n, b, op))))
        for b in range(2):
            self.assertEqual(through(MARK[b], START[0]), (START[1], '1'+'0'*b))

    def test_binary(self):
        for t, n, b in [('', 0, 0), ('H', 6, 1), ('C', 8, 1), ('CG', 3, 0),
                        ('CC', 3, 1), ('01C', 0, 0), ('CHG1', 1, 1)]:
            out = replay(n, b, t)
            self.assertEqual(out.digits, tuple(map(int, data(*execute(n, b, t)))))
            self.assertEqual(out.sweeps, sum(len(PATHS[op][0]) for op in t))

    def test_autonomous_growth(self):
        for b in range(2):
            for k in (0, 8, 45):
                out = replay(3, b, 'C', beats=k)
                n, low = execute(3, b, 'C')
                self.assertEqual(out.sweeps, 31+24+3*k)
                self.assertEqual(out.digits, (1,)*(n+1+k*low)+(0,)*low)

    def test_all_dispatch_states(self):
        self.assertEqual(len(POLICIES), 32)
        for b, i, m in product(range(2), range(5), range(32)):
            w = tuple(map(int, '1'*b+POLICIES[m]))
            self.assertEqual(drains((1+i) % 5, w), bool(m >> i & 1), (b, i, m))

    def test_previous_and_new(self):
        for a, b in product(range(2), repeat=2):
            out = replay(0, a, str(b), beats=1, mask=1)
            self.assertEqual(out.outcome, 'exhausted' if a and b else 'live')

    def test_invalid(self):
        c = Carry()
        for args in [(-1, 1, 'C'), (3, 2, ''), (1, 0, 'A')]:
            with self.assertRaises(ValueError):
                c.install(*args)
        for kwargs in [dict(beats=-1), dict(mask=1), dict(beats=5, mask=32)]:
            with self.assertRaises(ValueError):
                c.install(1, 0, '', **kwargs)
