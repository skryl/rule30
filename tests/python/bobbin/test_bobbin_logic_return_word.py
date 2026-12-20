from itertools import product
from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_program import replay
from research.bobbin.logic_return.bobbin_logic_return_word import (
    FILTER, TRANSFORM, Memory, events, evolve, run,
)
from tests.python.bobbin.test_bobbin_logic_return_program import follow


class MemoryTests(TestCase):
    def test_letter_proofs(self):
        for b in (0, 1):
            for symbol in ('0', '2'):
                expected = evolve(str(int(symbol)//2), str(b)).replace('1', '2')
                self.assertEqual(follow(TRANSFORM[b], symbol), (TRANSFORM[b], expected))
                match = '00000' if int(symbol) == 2*b else ''
                self.assertEqual(follow(FILTER[b], symbol*5), (FILTER[b], match))

    def test_all_histories_through_ten(self):
        seen = set()
        for k in range(11):
            for digits in product('01', repeat=k):
                word = evolve('01', ''.join(digits))
                pair = word.count('0'), word.count('1')
                self.assertNotIn(pair, seen)
                seen.add(pair)
        self.assertEqual(len(seen), 2047)

    def test_same_controller(self):
        # Changing the low data digit changes the final source appendant.
        a, c = (run('01', b, 2) for b in ('0', '1'))
        self.assertEqual(c.length, a.length+5)
        self.assertEqual((a.highs, a.phase, a.appendant),
                         ((0, 3, 3, 0, 2, 0, 3, 3, 3, 0, 0), 1, '00100'))
        self.assertEqual((c.highs, c.phase, c.appendant),
                         ((0, 3, 3, 2, 2, 0, 3, 3, 3, 0, 0), 2, '01000'))

    def test_repeated_rewrite(self):
        result = run('01', '11')
        self.assertEqual((result.length, result.commands), (3640343559395, 72690282760033))
        self.assertEqual(result.highs, (0, 3, 3, 2, 0, 2, 0, 2, 3, 3, 3))
        self.assertEqual((result.sweeps, result.phase, result.appendant), (103, 3, '0'))

    def test_filter(self):
        p = Memory()
        a, c = (tuple(map(p.text, row)) for row in (('1', '13', '2'), ('4', '31', '1')))
        banks = p.route(FILTER, a, c)
        for b in (0, 1):
            result = replay(*p.layout(banks, '1101', 5*2+b, records=True), 50)
            expected = ('1'+'0'*5+'13002', '4'+'0'*15+'31001')[b]
            self.assertEqual((result.cursor, result.highs), (0, tuple(map(int, expected))))

    def test_errors(self):
        self.assertEqual(events('0101', 2), 5+125+625*2)
        with self.assertRaises(ValueError):
            events('21')
        with self.assertRaises(ValueError):
            Memory().steps(-1)
