from itertools import product
from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_fold import drive
from research.bobbin.logic_return.bobbin_logic_return_pressure_short import (
    ACTIVE, EARLY, ENTER_DATA, ENTER_EMPTY, FINISH, GROW, LAND, LATE,
    LAUNCH, LEAVE_DATA, LEAVE_EMPTY, PAIR_FIRST, PAIR_LAST, START, UNIT,
    cost, number, phases, replay,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_direct import (
    PATH, PULSES, TERMINAL, lift,
)


class TestPressureShort(TestCase):
    def test_adapters(self):
        def terminal(w):
            return ''.join(TERMINAL[int(d)] for d in w)

        a = LAUNCH+lift(ENTER_DATA)+terminal(ENTER_EMPTY)
        b = lift(LEAVE_DATA)+terminal(LEAVE_EMPTY)+LAND
        for i in range(3):
            self.assertEqual(drive(ACTIVE[i], a), (PATH[i]+EARLY[i], ''))
            self.assertEqual(drive(PATH[i]+LATE[i], b), (START[i][1:], ''))
            if i < 2:
                self.assertEqual(drive(ACTIVE[i][:6], PAIR_FIRST), (PULSES[i], ''))
                self.assertEqual(drive(PULSES[i], PAIR_LAST), (START[i][1:7], ''))

    def test_histories(self):
        self.assertEqual(drive(GROW, '2'), (GROW, UNIT))
        for pair, n in product((False, True), range(3)):
            q = cost(('', '1'*n), pair)
            for i in range(2 if pair else 3):
                a, x, p, e = phases(i, q, n, pair)
                self.assertEqual('3'+e, a+'3')
                self.assertEqual([len(a), len(x), len(p)], [41+2*q]*3)
                self.assertEqual(x, ACTIVE[i]+'0'*(2*q)+FINISH[i])
                if i == 2:
                    self.assertEqual(a, x)
                    self.assertEqual(drive(p, '22'), (p, UNIT*2))
                else:
                    self.assertEqual(drive(a, UNIT*(1+i+5*2)), (x, UNIT*2))
                    self.assertEqual(drive(p, '22'), (p, '2'*(2*5**n)))

    def test_codes(self):
        words = [''.join(bits) for k in range(5) for bits in product('01', repeat=k)]
        self.assertEqual(len(set(map(number, words))), len(words))
        for a, b in product(words, repeat=2):
            self.assertEqual(number(a+b), number(a)+5**len(a)*number(b))
        for args in [(0, 4, 1), (1, 0, 1, True), (2, 1, 0, True), (0, 1, -1)]:
            with self.assertRaises(ValueError):
                phases(*args)

    def test_binary(self):
        for pair in (False, True):
            for bit in '01':
                r = replay(bit+'0', '01', ('0', '1'), pair=pair)
                self.assertEqual((r.front, r.pending, r.sweeps), ('0', '01'+bit, 43 if pair else 51))
        r = replay('', '01', ('0', '1'))
        self.assertEqual((r.front, r.pending, r.result), ('10', '', 'change stacks'))
        self.assertEqual(replay('', '', ('0', '1'), empty=True).result, 'drains')
        self.assertEqual(replay('1', '10', ('', '01')).pending, '1001')
        with self.assertRaises(ValueError):
            replay('', '00', ('0', '1'), empty=True)
        with self.assertRaises(ValueError):
            replay('', '', ('0', '1'), pair=True)
