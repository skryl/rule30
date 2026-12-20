from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_ages import UNIT
from research.bobbin.logic_return.bobbin_logic_return_fold import sweep
from research.bobbin.logic_return.bobbin_logic_return_prism import (
    ENTRIES, Controls, Model, controls, jobs, read_hits, replay, report,
)

ROWS = [
    '4 3 43133102030 0301423444 1011414',
    '5 3 43133102030 1424104123 010104012140',
    '7 3 43133102030 1424104444 10112141121411211141101112',
]


class TestJoint(unittest.TestCase):
    def test_lift(self):
        self.assertEqual(ENTRIES, (
            '4244103244', '4244101024', '4244101024', '4244101044', '4244101044',
            '0024444414', '0024444414', '0024444444'))
        left, right = jobs(ROWS)
        self.assertEqual(left.command(),
                         '3:43133102030:4:5 4244101044 0024444414 0301423444 1424104123')
        self.assertEqual(right.q, '1424104444')
        for lines in (ROWS+[ROWS[0]], [ROWS[0]+'0'], [ROWS[0].replace('4 3', '9 3')]):
            with self.assertRaises(ValueError):
                list(jobs(lines))

    def test_direct_sweep(self):
        for phase in range(5):
            for h, a, m, v, t in product(('', '4', '03', '142'), repeat=5):
                state = Model(phase, h, a, m, v, t)
                z = state.advance()
                if z is None:
                    self.assertTrue('3' in a or '3' in v)
                else:
                    self.assertEqual((z.phase, ''.join(z[1:])), sweep(phase, h+a+m+v+t))

    def test_lock(self):
        for h, m, t in product(('', '042', '21', '414'), repeat=3):
            z = Model(4, h, '', m, '', t)
            for _ in range(8):
                self.assertTrue(z.locked())
                z = z.advance()
        self.assertTrue(Model(3, '', UNIT, '1', '22222', '0').target())

    def test_replay(self):
        task = next(jobs(ROWS))
        word = '44332403432442330200'
        pair = controls(task, word)
        self.assertEqual(sweep(0, pair.last), (3, '43133102030'))
        self.assertEqual(sweep(0, pair.middle)[0], 1)
        result = [f'hit {task.name} 20 {word}', f'{task.name} mass<= 20 candidates 1 hits 1']
        hits, unique, reasons, latest, alive = report({task.name: task}, result, 20, 20)
        self.assertEqual((hits, unique, sum(reasons.values()), alive), (1, 1, 2, []))
        self.assertLessEqual(latest, 13)
        self.assertEqual(replay(pair, True, 2), ('open', 2))
        self.assertEqual(replay(Controls('', ''), False, 0), ('open', 0))
        for wrong in (result[:-1], result[1:], [result[-1].replace('hits 1', 'hits 0')]*2):
            with self.assertRaises(ValueError):
                list(read_hits({task.name: task}, wrong, 20))
        with self.assertRaises(ValueError):
            controls(task, '444')
