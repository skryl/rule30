import unittest

from research.bobbin.logic_return.bobbin_logic_return_cycler_relay import (
    ACTIVE, COMMON, FINAL, IDLE, LEFT, OUT, READ, RIGHT, ZERO_TEST,
    address, block, data, tape, verify,
)


class TestCyclerRelay(unittest.TestCase):
    def test_self_issued(self):
        self.assertEqual((len(LEFT), len(RIGHT), len(IDLE)), (151, 174, 11))
        self.assertEqual(''.join(RIGHT[i] for i in COMMON), IDLE)
        self.assertEqual(block(ACTIVE, LEFT), ('024024', LEFT+'0'))
        self.assertEqual(block('024024', RIGHT), (OUT, RIGHT))
        self.assertEqual(block(ACTIVE, IDLE), (OUT, IDLE))
        for b in (0, 1):
            w = data(b, 13)
            for i in range(1, 21):
                q, w = block(ACTIVE, w)
                self.assertEqual((q, w), (OUT, data(b, 13+i*b)))
            self.assertEqual(block(READ, w)[0], FINAL)

    def test_all_addresses(self):
        labels = set()
        for b in (0, 1):
            for n in range(5):
                a, q, z = address(b, n)
                self.assertEqual((a+1) % 5, n)
                self.assertEqual((a, q, z), address(b, n+35))
                labels.add((a, q))
        self.assertEqual(len(labels), 10)

    def test_positive_only_slots(self):
        low = tape(0, '000', 3)
        high = tape(1, '000', 3)
        data = tape(1, '111', 3)
        self.assertEqual({len(low), len(high), len(data)}, {98190})
        self.assertEqual(sum(a != b for a, b in zip(low, high)), 314)
        self.assertTrue(all(a <= b for a, b in zip(low, high)))
        self.assertEqual([i for i, pair in enumerate(zip(high, data)) if pair[0] != pair[1]],
                         [755, 760, 765])

    def test_literal_source(self):
        self.assertEqual(verify(0, '101', 3), (3130848, '0'))
        self.assertEqual(verify(1, '101', 3), (3166896, '1'))
        for b in (0, 1):
            for n in range(5):
                table = ['0']*10
                table[5*b+n] = '1'
                self.assertEqual(verify(b, '1'*n, 0, ''.join(table))[1], '1')

    def test_validation(self):
        for x in ((1, 'x', 3, ZERO_TEST), (2, '100', 2, ZERO_TEST),
                  (0, '11', -1, ZERO_TEST), (0, '', 1, '101')):
            with self.assertRaises(ValueError):
                tape(*x)


if __name__ == '__main__':
    unittest.main()
