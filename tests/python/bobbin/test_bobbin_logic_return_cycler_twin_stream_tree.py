from unittest import TestCase

from research.bobbin.logic_return import (
    bobbin_logic_return_cycler_twin_stream as stream,
    bobbin_logic_return_cycler_twin_stream_tree as tree,
)
from research.bobbin.logic_return.bobbin_logic_return_cycler_relay import block
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import deposit


def labels(dag, i):
    if i <= 5:
        return '' if not i else str(i-1)
    a, b = dag.nodes[i]
    return labels(dag, a)+labels(dag, b)


class TestLiveTree(TestCase):
    def test_program(self):
        dag = tree.Labels()
        for text in ('', '03421', tree.LEFT, tree.RIGHT):
            for k in (0, 1, 2, 5, 10, 63):
                i = dag.deposit(k, dag.literal(text))
                self.assertEqual(stream.digits(labels(dag, i)), deposit(k, stream.digits(text)))

    def test_trigger(self):
        dag = tree.Labels()
        l = labels(dag, dag.lift('0000', '0014', dag.literal(tree.LEFT)))
        r = labels(dag, dag.lift('001', '000', dag.literal(tree.RIGHT)))
        for a in range(5):
            for n in range(10):
                x = l+'3'*(n+4-a)+'0'*5+'3'*(4*n+a+1)+r
                p = tree.CLOCK[n % 5 != a]
                self.assertEqual(block(p, x), (p[1:]+'0', ''))

    def test_banks(self):
        for b, p in enumerate(tree.CLOCK):
            for i in range(2):
                self.assertEqual(block(p, str(2-i)),
                                 (p, ''.join(map(str, stream.bank(stream.CHANGE[b][i])))))
            for j in range(2):
                for i, u in enumerate(tree.PACKET[j]):
                    self.assertEqual(block(p[4:], u), (p[4:], str(i) if b == j else ''))

    def test_steady(self):
        self.assertEqual(tree.expected('01', '0101', tree.EXAMPLE),
                         (((13, 0, 1), (18, 1, 1)), '11101111011101111011101', '3'))

    def test_two_raw(self):
        r = tree.replay('01', '0011')
        self.assertEqual(r[:6], (326763163665, ((10, 0, 0), (17, 2, 0)),
                                 '001001000100100010010001', '0', 166, 43008577600591))
