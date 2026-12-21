import unittest
from itertools import product

from research.bobbin.logic_return.bobbin_logic_return_cycler_twin import (
    BASE, RENEW, REPLY, ROOT, UNIT, Control, Op, block, checks, control_word, factor, paths, replay,
)
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert


class TestTwin(unittest.TestCase):
    def test_five_digits(self):
        for r, p in enumerate(BASE):
            self.assertEqual(len(p), 41)
            self.assertEqual(block(p, UNIT*25), (p, '2'))
            self.assertEqual(block(p, UNIT*r), (REPLY[r], ''))
            self.assertEqual(block(p, UNIT*(75+r)), (REPLY[r], '222'))
            self.assertEqual(int(REPLY[r][0]), (4+2*r) % 5)
        self.assertEqual(block(RENEW, '2'), (RENEW, UNIT))

    def test_scales(self):
        for a in (0, 1, 2, 5, 11, 25, 625):
            self.assertEqual(block(factor(a), '2'), (factor(a), '2'*a))

    def test_paths(self):
        for left, r, a, show in product((False, True), range(4), (1, 625), (False, True)):
            (mark, first), (mid, second), (last, close) = paths(left, r, Op(a, 10, show))
            self.assertEqual('4'+close, mark+'4')
            self.assertEqual(len(mark), 48 if a == 1 else 196)
            self.assertEqual(block(mark, '2'), (mark, '2'))
            self.assertEqual(block(mark[:42], '2'), (mark[:42], '1' if show else '2'))
            active, result, passive = (first, mid, second) if left else (second, last, first)
            self.assertEqual(block(active, UNIT*(25+r)), (result, '2'*a))
            self.assertEqual(block(passive, '22'), (passive, UNIT*2))

    def test_mandatory_prefix(self):
        for r, a in product(range(3), (1, 625)):
            marker = paths(True, r, Op(a, 0, False))[0][0]
            self.assertEqual(block(marker[1:]+'4', ROOT)[1], ROOT)
            expected = '341341313'+('33' if a == 1 and r == 2 else '')
            self.assertEqual(block(marker, '341341313')[1], expected)

    def test_joint_normalization(self):
        # One digit only. This is not a certificate across all branches.
        op = Op(1, 0, False)
        empty = Control('', '', '')
        def route(s, t):
            return ''.join(map(str, convert(tuple(map(int, s)), tuple(map(int, t)), ())))
        c = Control(*(route(s, t) for s, t in paths(False, 1, op)))
        self.assertTrue(checks(False, 1, op, c, empty))
        self.assertFalse(checks(False, 1, op, c, Control('', '', '1')))

    def test_pop_binary(self):
        self.assertEqual(replay(False, 1, Op(1, 0, True), 2, 3),
                         (674364, 48, 24961476, True, (4, (2,)+(3, 0, 3)*3+(2, 2))))

    def test_push_binary(self):
        report = replay(True, 2, Op(625, 51, False), 0, 2)
        self.assertEqual(report, (20738334, 196, 8212997421, False,
                                  (4, (2,)*52+(3, 0, 3)*2)))

    def test_successor_binary(self):
        v = Control('43', '20', '211')
        w = control_word(False, v, 3, 3)
        report = replay(True, 3, Op(1, 1, False), 2, 3, v)
        self.assertEqual(report.final, (4, tuple(map(int, '2'+w))))

    def test_domain(self):
        for op in (Op(-1, 0, False), Op(1, -1, True)):
            with self.assertRaises(ValueError):
                paths(True, 1, op)
        with self.assertRaises(ValueError):
            paths(False, 4, Op(1, 0, False))
