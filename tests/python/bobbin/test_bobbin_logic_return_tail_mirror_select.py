"""Independent replays of the exact conditional calls on the binary appendants."""
from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_select import (
    GATES, Select, State, digits, one_way, replay, run, script,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


def live(s):
    q, v = s
    return v and ((q == 0 and max(v) <= 2) or (q == 4 and 3 not in v))


class SelectTests(unittest.TestCase):
    def test_low_and_zero(self):
        for n, b in product((0, 1, 12, 157), range(2)):
            for kind, halt in [('clear', not b), ('set', b), ('zero', not (n or b))]:
                r = run(*Select().gate(n, b, kind, ''), len(GATES[kind][0]))
                s = send(*send(*r.state))
                self.assertTrue(not s.ones if halt else live(s), (n, b, kind))

    def test_spawn(self):
        for m, b in product((0, 9), range(2)):
            for k in (1, 7):
                out = run(*Select().gate(3, b, 'start', '0'*m), 22+3*k)
                if not b:
                    self.assertFalse(out.state.ones)
                else:
                    self.assertEqual(out.state, State(4, (1,)*4+((1,)*k+(4,))*(m+1)))

    def test_conditional_launch(self):
        for v, b in product(('', '12304', '004341'), range(2)):
            out = run(*Select().gate(5, b, 'start', one_way(v)), 28)
            if b:
                self.assertEqual(out.state, State(4, (1,)*7+(2,)+digits(v)))
            else:
                self.assertFalse(out.state.ones)

    def test_all_cursor_pairs(self):
        for p, q in product(range(5), repeat=2):
            arms = State(p, digits('21043')), State(q, digits('34101012'))
            for b in range(2):
                out = replay(5, b, 7, arms)
                cursor, t = arms[b]
                self.assertEqual(out.state, State(cursor, (1,)*5+t+((cursor+2) % 5,)*7))
                self.assertEqual(out.bits, 5*(5+1+len(script(arms))+7))
                self.assertLessEqual(len(script(arms)), 9300+1170*13)

    def test_one_changed_high(self):
        arms = State(0, digits('122')), State(0, digits('11022'))
        pairs = [Select().install(4, b, 3, arms) for b in (0, 1)]
        words = [raw.bits(node) for raw, node in pairs]
        self.assertEqual(len(words[0]), len(words[1]))
        self.assertEqual([i for i, (a, b) in enumerate(zip(*words)) if a != b], [20, 22])
        for n, m, b in product((0, 2, 29), (0, 3, 37), range(2)):
            report = replay(n, b, m, arms)
            self.assertEqual(report.state, State(0, (1,)*n+arms[b].ones+(2,)*m))

    def test_invalid(self):
        arms = State(0, ()), State(4, ())
        for args in [(-1, 0, 0, arms), (1, 3, 1, arms), (1, 0, -1, arms),
                     (0, 1, 0, (State(5, ()), arms[0])), (1, 1, 1, (State(3, (9,)), arms[1]))]:
            with self.assertRaises(ValueError):
                replay(*args)
