import unittest

from research.bobbin.logic_return.bobbin_logic_return import replay as literal
from research.bobbin.logic_return.bobbin_logic_return_cycler import (
    BUD, CHARGED, GATE, HISTORY, LETTERS, MIDDLE, PLAIN, TAIL, Cycler, bank, branch, feedback, growth,
    instruction, mix, replay,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan, send


def script(last):
    return (3, (3, 4), 4, (2, 1), last, (3, 1))


class TestCycler(unittest.TestCase):
    def test_each_address_on_both_routes(self):
        for path, result in ((CHARGED, (2, 2, 3, 0, 0, 0)), (PLAIN, (2,))):
            for i in range(5):
                word = (0,)*5
                for p in map(int, str(i)+path+'0'):
                    q, word = send(p, word)
                    self.assertEqual(q, p)
                self.assertEqual(word, result if i == 2 else ())

    def test_stream_cost(self):
        c = Cycler()
        for plain in (False, True):
            raw, baseline = c.start((), plain=plain)
            cost = raw.length[baseline]
            for ops, extra in ((script(1), 12), ((0, (4, 0)), 2),
                               ((1, 3, (4, 1031)), 1034)):
                raw, node = c.start(ops, plain=plain)
                self.assertEqual(raw.length[node], cost+25*extra)

    def test_literal_handoff(self):
        raw, node = Cycler().start(script(1))
        k, queue = literal(raw.bits(node), 54)
        self.assertEqual(k, 8706109)
        self.assertEqual(scan(k, queue), State(0, (2, 2, 3, 0, 0, 0)*6))

    def test_zero_and_five_tests(self):
        self.assertEqual(replay([(2, 1)]).state, State(0, ()))
        row = [op for i in range(1, 6) for op in (1, (i % 5, i))]
        self.assertEqual(replay(row, plain=True).state, State(0, (2,)*15))
        self.assertEqual(replay(script(2), plain=True).state, State(0, (2,)*5))

    def test_both_quotient_outputs(self):
        for last, offset, cmd, state in ((1, 0, 10345238873, State(0, (3, 4, 0, 2))),
                                         (2, 1, 10279149248, State(3, (0, 2, 1, 2)))):
            r = branch(script(last))[offset]
            self.assertEqual(r, (61716180, 90+offset, cmd, state))

    def test_regeneration(self):
        unit = tuple(map(int, BUD))
        for i in range(5):
            word = unit
            route = str(i)+PLAIN+'0'+HISTORY[5]
            self.assertEqual(len(route), 105)
            for k, p in enumerate(map(int, route)):
                q, word = send(p, word)
                self.assertEqual(q, (p+(k == 0)) % 5)
            self.assertEqual(word, unit*(1+(i == 1)))
        self.assertEqual(growth(0), (180, 0, 0, State(0, unit)))
        self.assertEqual(growth(1), (924165, 105, 126616734, State(0, unit*6)))

    def test_hold_or_double(self):
        unit = tuple(map(int, GATE))
        for i in range(5):
            word = unit
            for p in map(int, str(i)+TAIL):
                q, word = send(p, word)
                self.assertEqual(q, p)
            self.assertEqual(word, unit*(1+(i == 4)))
        self.assertEqual(bank('4'), (656410, 87, 68741559, State(0, unit*2)))

    def test_feedback(self):
        word = tuple(map(int, GATE))
        for s in range(5):
            for k in range(3):
                n = s+5*k
                c = '00'+'1'*n+'000'
                for p in map(int, '0'+TAIL):
                    q, c = send(p, tuple(map(int, c)))
                    self.assertEqual(q, p)
                self.assertEqual(c, tuple(map(int, '222223'*(5+n)+'22222')))
        self.assertEqual(feedback(4, 1, 4), (2876405, 174, 1093723989, State(0, word*12)))

    def test_mixed_pulses(self):
        def digits(word):
            return tuple(map(int, ''.join(LETTERS[x] for x in word)))

        for push, subst in [(0, ('AB', 'ABB')), (2, ('BA', 'BAA'))]:
            for x, dest in zip('AB', subst):
                word = digits(x)
                for p in map(int, str(push)+MIDDLE[1:]):
                    q, word = send(p, word)
                    self.assertEqual(q, p)
                self.assertEqual(word, digits(dest))
        self.assertEqual(mix('1'), (2870880, 174, 1091486349,
                                    State(0, digits('A'+'BA'+'BAA'+'B'))))

    def test_instructions(self):
        self.assertEqual([instruction(x) for x in '3 3:4 4 2:1 1 3:1'.split()],
                         list(script(1)))
        for text in ('-1', '5:3', '2:-1', '2:0:3'):
            with self.assertRaises(ValueError):
                instruction(text)
        for x in (-1, 5, True, (0, -1), (-1, 30), (1, 2, 3)):
            with self.assertRaises(ValueError):
                Cycler().program([x])


if __name__ == '__main__':
    unittest.main()
