from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_ages import UNIT
from research.bobbin.logic_return.bobbin_logic_return_combined import (
    Model, jobs, replay, report,
)
from research.bobbin.logic_return.bobbin_logic_return_fold import sweep
from research.bobbin.logic_return.bobbin_logic_return_prism import controls


class TestCombined(unittest.TestCase):
    def test_matching(self):
        tasks = list(jobs())
        self.assertEqual(len(tasks), 15)
        task = tasks[5]
        self.assertEqual(task.command(), '0::1:7 4244101024 0024444444 3213034241 4034444444')
        word = '2303420224203133'
        c = controls(task, word)
        self.assertEqual(c.last, '')
        self.assertEqual(sweep(0, c.middle)[0], 4)
        self.assertEqual(replay(c.middle, True, 20), ('locked', 4, None))
        self.assertEqual(replay(c.middle, False, 20), ('drift', 13, None))
        result = [f'hit {task.name} 16 {word}', f'{task.name} mass<= 16 candidates 1 hits 1']
        self.assertEqual(report({task.name: task}, result, 16, 20),
                         ({'locked': 1, 'drift': 1}, {4: 1}, []))
        _, _, pending = report({task.name: task}, result, 16, 4)
        self.assertEqual(pending[0][1], [('open', 4, None)]*2)

    def test_every_population(self):
        for p in range(5):
            for h, a, c in product(('', '2', '3', '04', '33333'), repeat=3):
                m = Model(p, h, a, c)
                t = m.advance()
                if t is None:
                    self.assertEqual(a, '3')
                    continue
                for n in (0, 1, 4):
                    self.assertEqual(sweep(p, h+a*n+c),
                                     (t.phase, t.head+t.bulk*n+t.control))

    def test_empty_control_allowed(self):
        self.assertTrue(Model(3, '', UNIT, '').target())
        self.assertFalse(Model(3, UNIT, UNIT, '').target())
        self.assertFalse(Model(4, '', UNIT, '3').locked())
        self.assertFalse(Model(4, '3', UNIT, '').locked())
        self.assertTrue(Model(4, '', UNIT, '').locked())
