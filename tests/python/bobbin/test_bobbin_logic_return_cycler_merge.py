import unittest

from research.bobbin.logic_return.bobbin_logic_return_cycler_merge import (
    COLLAPSE, SUM, dispatch, plan, route, weighted,
)
from research.bobbin.logic_return.bobbin_logic_return_cycler_relay import block


class TestCyclerMerge(unittest.TestCase):
    def test_two_certificates(self):
        self.assertEqual(block(COLLAPSE, '141144'), (COLLAPSE, '1'*9))
        self.assertEqual(block(SUM, '2002022'), (SUM, '0'*7))

    def test_aged(self):
        for j in (0, 1, 5, 9, 31):
            p = route(j)
            self.assertEqual(len(p), 68+3*j)
            self.assertEqual(block(p, '220202'), (p, '0'*(4+2*(j+2))))

    def test_positive_pairs(self):
        for a in (1, 2, 3, 4, 5, 11, 17):
            for b in (1, 2, 3, 4, 5, 7, 13):
                p = plan(a, b)
                self.assertLessEqual(len(p), 135+8*(a+b))
                self.assertEqual(block(p, '20202'), (p, '0'*(2*a+3*b)))

    def test_weighted_binary(self):
        self.assertEqual(weighted(7, 11, 2, 3), (1894675, 101, 250660527, (0, (0,)*43)))

    def test_both_choices(self):
        self.assertEqual(dispatch(5, 0, 2, 1), (221359070, 130, 95885703620, (0, ())))
        self.assertEqual(dispatch(5, 2, 2, 1), (221359080, 130, 95885672025, (0, (0,))))

    def test_domain(self):
        with self.assertRaises(ValueError):
            plan(0, 1)
        with self.assertRaises(ValueError):
            route(-1)
        with self.assertRaises(ValueError):
            dispatch(5, 1, 2, 1)
