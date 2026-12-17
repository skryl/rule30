from itertools import product
import unittest

from research.queue_dial.parity.queue_dial_parity import collapse, replay, scale, source


class Parity(unittest.TestCase):
    def test_generation(self):
        for n in (2, 4, 8):
            for bits in product("01", repeat=n):
                x = "".join(bits)
                self.assertEqual(collapse(x), "0010001000"+str(sum(map(int, bits)) % 2)+"000000")

    def test_literals(self):
        n = 16
        a = "0"*n
        for i in range(n):
            b = a[:i]+"1"+a[i+1:]
            differences = [j for j, (r, s) in enumerate(zip(source(a), source(b))) if r != s]
            self.assertEqual(differences, [4*(148*n-8+i)+2, 4*(160*n-6+i)+2])
            self.assertEqual(scale(b)[1]-scale(a)[1], 2)

    def test_raw(self):
        for x in ("00", "01", "10", "11", "1010", "1101", "01100100"):
            _, j, echoes, width, event, other = replay(x)
            self.assertEqual(j, 42624*len(x)-290)
            self.assertGreater(echoes, 0)
            self.assertEqual((width, event, other),
                             (10, 43, None) if x.count("1") % 2 else (54, None, 43))
