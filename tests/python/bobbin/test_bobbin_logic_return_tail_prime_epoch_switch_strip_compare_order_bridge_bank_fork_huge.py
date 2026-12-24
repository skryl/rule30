"""Short cone checks for the two-pin program with an extra high at 122."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_huge as fork


class StripCompareOrderBridgeBankForkHugeTest(TestCase):
    def test_literals(self):
        base = 0x42fd60f56377f6daf2ecc4c022a0a2
        for q, r in fork.window.PAIRS:
            row = fork.initial(q, r)
            bits = base+(q << 29)+(r << 117)+(1 << 121)
            self.assertEqual(row.start, 1)
            self.assertEqual(row.data, f"{bits:0122b}"[::-1])
            self.assertEqual(row.right, "0")
            self.assertEqual([row[i] for i in range(-30, 1)],
                             [0xc5b27e >> (i % 28) & 1 for i in range(-30, 1)])
        with self.assertRaises(ValueError):
            fork.initial(0, 0, 119)

    def test_control(self):
        windows = [(t, 1-t, 121) for t in range(161)]
        for q in (0, 1):
            answers = []
            for r in (0, 1):
                _, frames = fork.window.sample(fork.initial(q, r), windows)
                _, expected = fork.window.sample(fork.initial(q, r, None), windows, "python")
                self.assertEqual(frames, expected)
                self.assertEqual(int(frames[45][117]), q & (1-r))
                answers.append(frames)
            for t, (a, b) in enumerate(zip(*answers)):
                self.assertEqual(a[117] != b[117], bool(q or t <= 44))
