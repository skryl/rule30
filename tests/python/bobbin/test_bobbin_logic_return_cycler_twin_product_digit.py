from io import BytesIO
from struct import iter_unpack, unpack
import unittest

from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_product_digit import (
    COMMON, EXAMPLE, PATH, dump, predict, stage,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_trio import (
    DIGITS, ENTER, LEAVE, PULSES, UNIT, deploy,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def check(path, word):
    q, v = drive(tuple(map(int, path)), tuple(map(int, word)))
    return ''.join(map(str, q)), ''.join(map(str, v))


class DigitTest(unittest.TestCase):
    def test_binary_graph(self):
        stream = BytesIO()
        dump(stream, [], 1, '04')
        stream.seek(0)
        nodes, root, sweeps, decision = unpack('<IIII', stream.read(16))
        self.assertEqual((sweeps, decision), (0, 0))
        words = ['', '0', '1']
        for a, b in iter_unpack('<II', stream.read()):
            words.append(words[a]+words[b])
        self.assertEqual(len(words), nodes)
        expected = ''.join('0'*int(d) + '1' + '0'*(4-int(d)) for d in UNIT+'04')
        self.assertEqual(words[root], expected)

    def test_joint(self):
        for d, code in enumerate(COMMON):
            self.assertEqual(sorted(code), sorted('000022345'))
            word = deploy(code)
            self.assertEqual(len(word), 2404)
            for p in PULSES:
                self.assertEqual(check(p, word), (p, str(d)))

    def test_quotient(self):
        for i in range(3):
            for a in (0, 1, 7):
                route = stage(i, a)
                self.assertEqual(len(ENTER[i]+route), 98)
                for x in (0, 1, 8):
                    row = UNIT * (5*x + DIGITS[i])
                    self.assertEqual(check(ENTER[i]+route, row),
                                     (LEAVE[i]+route, '4'*x if a else ''))

    def test_rewrite(self):
        self.assertEqual(len(PATH), 120)
        for k in (0, 1, 6, 10):
            for y, z in ((0, 3), (1, 0), (4, 2)):
                row = '4'*y + '1'*(5*z)
                route = '4'*(15*k+9) + PATH
                self.assertEqual(check(route, row), (route, UNIT*((k+1)*y+z)))

    def test_two_reads(self):
        for j in range(50):
            self.assertEqual(predict([EXAMPLE]*2, 25*j+3), (544, 4))
            self.assertEqual(predict([EXAMPLE]*2, 25*j+23), (694, 77*j+58))
        for n in (0, 2, 10, 22):
            with self.assertRaises(ValueError):
                predict([EXAMPLE], n)


if __name__ == '__main__':
    unittest.main()
