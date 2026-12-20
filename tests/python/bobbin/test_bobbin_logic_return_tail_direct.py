"""Three-way unframed control on the original binary Bobbin source."""

import unittest

from research.bobbin.logic_return.bobbin_logic_return_ages import UNIT, value
from research.bobbin.logic_return.bobbin_logic_return_calls import execute
from research.bobbin.logic_return.bobbin_logic_return_tail import matches
from research.bobbin.logic_return.bobbin_logic_return_tail_direct import (
    FIRST, OUTPUT, PATH, SHARED, START, TERMINAL, Direct, constraints, cost, lift, moves,
    replay, widen, windows,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class Unframed(unittest.TestCase):
    def sends(self, s, u, t, v):
        self.assertEqual(drive(tuple(map(int, s)), tuple(map(int, u))),
                         (tuple(map(int, t)), tuple(map(int, v))))

    def test_primitive(self):
        for i, p in enumerate(FIRST):
            for bit, w in enumerate(SHARED):
                self.sends(p, w, p, '' if i == 2 else '13'[bit])
            for d, w in enumerate(TERMINAL):
                self.sends(p, w, p, str(d) if i == 2 else '')
                self.sends(p+'1', lift(moves(d)), p+'1', '' if i == 2 else str(d))

    def test_routes(self):
        for app in [('', ''), ('0', '1'), ('', '01'), ('000', '10')]:
            q = cost(app)
            for i, w in enumerate(windows(app)):
                a, x = widen(START[i], q), widen(OUTPUT[i], q)
                self.assertEqual(len(a), 81+q)
                self.assertEqual(len(x), len(a))
                self.assertEqual(len(PATH[i]+w), len(a))
                if i == 2:
                    self.assertEqual(a, x)
                    self.sends(PATH[i]+w, '2', PATH[i]+w, UNIT)
                else:
                    self.sends(a, UNIT*(1 if i else 3), x, '')
                    self.sends(x, UNIT*5, x, UNIT)
                    self.sends(PATH[i]+w, '2', PATH[i]+w, '2'*(5**len(app[i])))
        self.assertEqual(len(tuple(constraints())), 6)
        self.assertEqual(cost(('', '01')), 6)
        self.assertRaises(ValueError, cost, ('0',))
        self.assertRaises(ValueError, cost, ('', '02'))

    def test_one_controller(self):
        machine = Direct()
        targets = [('2', '330'), ('013', '43'), ('11', '104')]
        nodes = [tuple(map(machine.text, pair)) for pair in targets]
        controls = machine.assemble(('', '1'), nodes[:2], nodes[2], False)
        for i, (front, x, y) in enumerate([('010', '10', '011'), ('110', '10', '0111'),
                                           ('', '110', '')]):
            raw, node = machine.board(controls, front, '011')
            _, t, _, raw, node = execute(raw, node, 81)
            m, z = targets[i]
            self.assertTrue(matches(raw, node, t, (
                (UNIT, value(x)), (m, 1), ('2', value(y[::-1])), (z, 1))))

    def test_extra_capacity(self):
        a = replay('10', '01', ('', '10'))
        b = replay('', '011', ('', '10'))
        self.assertEqual((a.sweeps, a.front, a.pending), (87, '0', '0110'))
        self.assertEqual((b.sweeps, b.front, b.pending), (87, '110', ''))

    def test_empty(self):
        a = replay('', '', ('', '1'), empty=True)
        b = replay('0', '', ('', '1'), empty=True)
        self.assertEqual((a.sweeps, a.result), (81, 'drains'))
        self.assertEqual((b.sweeps, b.result, b.front, b.pending), (81, 'pop and push', '', ''))
        self.assertRaises(ValueError, replay, '', '1', ('', '1'), empty=True)


if __name__ == '__main__':
    unittest.main()
