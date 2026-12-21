from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import (
    bobbin_logic_return_cycler_twin_stream as stream,
    bobbin_logic_return_cycler_twin_stream_repeat as repeat,
)
from research.bobbin.logic_return.bobbin_logic_return_cycler_relay import block
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan


class TestStreamRepeat(TestCase):
    def test_interior(self):
        for j, p in enumerate(stream.PHASES):
            t = ''.join(map(str, repeat.BRIDGE[j]))
            self.assertEqual(block('44444', t), (p, ''))
            x = str(j+1)
            u = str(2-j)
            self.assertEqual(block('0'*63, x), ('0'*63, u))
            self.assertEqual(block('0'*35, u), ('0'*35, x))
            for d in range(5):
                s = stream.COLLAPSE[:-1]+str((d-3) % 5)
                self.assertEqual(block(s, x), (s, str(d)))

    def test_successors(self):
        for k in range(5):
            for bits in product('01', repeat=k):
                w = ''.join(bits)
                self.assertEqual(repeat.answer(w), scan(0, stream.install('', w)))

    def test_raw_binary(self):
        a = repeat.replay('01', '0011')
        b = repeat.replay('01', '0101')
        self.assertEqual(a[:6], (88185938555, '1101101101', '0', '01010010100101001',
                                 123, 6030880994404))
        self.assertEqual(b[:6], (88185938555, '1011010110101', '1', '110111011011101101',
                                 123, 6031435275255))
