from itertools import product
from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return import sweep
from research.bobbin.logic_return.bobbin_logic_return_tail_boundary import (
    DELTA, UNIT, run, seed, signed, trace,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan


class BoundaryTest(TestCase):
    def test_first_hit(self):
        for n in (*range(1, 126), 625, 1250):
            m = n
            t, word = 0, seed(n)
            i = 0
            while m % 5 == 0:
                for d in DELTA:
                    t, word = sweep(t, word)
                    word += '0'*(10+d)
                    i += 1
                m //= 5
                self.assertEqual(scan(t, word), (4, UNIT*m))
            for d in DELTA[:2]:
                t, word = sweep(t, word)
                word += '0'*(10+d)
            self.assertTrue(word.startswith('001'))
            want = (t+2, (m+1) % 5, i+2)
            self.assertEqual(run(n), want)
            self.assertEqual(run(n, rolling=True), want)

    def test_plain_gap(self):
        for m in (1, 2, 5):
            a = b = (0, seed(5*m))
            for i in range(3):
                a = sweep(*a)
                t, word = sweep(*b)
                b = (t, word+'0'*(10+DELTA[i]))
            self.assertEqual(a[1], word)
            self.assertEqual((scan(*a).write, scan(*b).write), (4, 1))
            self.assertEqual((scan(*a).ones[0], scan(*b).ones[0]), (1, 3))

    def test_latch(self):
        for w in product((0, 1), repeat=11):
            count, edge = signed(sum(w[:-1]), w[0], w[-1])
            self.assertEqual(count, sum(w[1:]))
            age = 10
            for bit in w[:-1]:
                age = 0 if bit else min(age+1, 10)
            self.assertEqual(edge, age == 9 and not w[-1])

    def test_raw_meter(self):
        bits = seed(1)
        _, probes, gates = trace(bits)
        padded = '0'*10+bits
        self.assertEqual(probes, ''.join(str(int('1' not in padded[i:i+10]))
                                         for i in range(len(bits)+1)))
        self.assertEqual(gates, (bits.rfind('1')+10,))

    def test_invalid(self):
        for n in (-1, 0):
            with self.assertRaises(ValueError):
                run(n)
        with self.assertRaises(ValueError):
            trace('2')
