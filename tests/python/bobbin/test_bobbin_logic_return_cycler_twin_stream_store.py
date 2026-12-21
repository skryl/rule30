from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import (
    bobbin_logic_return_cycler_twin_stream_store as store,
    bobbin_logic_return_cycler_twin_stream_tree as tree,
)
from research.bobbin.logic_return.bobbin_logic_return_cycler_relay import block


def compact(text):
    p, data = 0, ''
    for d in text:
        q = (int(d)-1) % 5
        data += '1'*((q-p) % 5)+'2'
        p = q
    return data+'1'*(-p % 5)


def wait(n, text):
    """Short version on the six decisive phases of every lap."""
    if not n:
        return text
    k = (n-1)//2
    return wait(k, store.OPEN)+compact(wait(n-1-k, text))+wait(k, store.CLOSE)


class TestLiveStore(TestCase):
    def test_ports(self):
        for b, p in enumerate(store.IDLE):
            q, s = store.READ[b], store.PATH[b]
            self.assertEqual(block(p, store.OPEN), (q, ''))
            self.assertEqual(block(q, store.CLOSE), (p, ''))
            self.assertEqual(block(p, store.FRONT), (s, ''))
            self.assertEqual(block(s, store.BACK), (p, ''))
            self.assertEqual(block(s+'0', store.END), (p+'0', ''))
            for text in ('', '0', '01234', tree.RIGHT):
                self.assertEqual(block(p, compact(text)), (p, compact(text)))
                self.assertEqual(block(q, compact(text)), (q, text))

    def test_unknown_decisions(self):
        text = '04032211'
        for n in range(6):
            initial = wait(n, text)
            for path in product(store.IDLE, repeat=n):
                line = ''.join(path)
                self.assertEqual(block(line, initial), (line, text))

    def test_periods(self):
        for x, y in product(range(5), repeat=2):
            for a in range(5):
                start, period = (3, 18) if a else (1, 16)
                b = store.decisions(x, y, str(a)*80)
                self.assertEqual(b[start:-period], b[start+period:])

    def test_binary(self):
        r = store.replay('01', '01', '40')
        self.assertEqual(r[:5], (90495085, ((5, 4, 1), (8, 0, 1)),
                                 '1011010110101', 158, 3796836110))
