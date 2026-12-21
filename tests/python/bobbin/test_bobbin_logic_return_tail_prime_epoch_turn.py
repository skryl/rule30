import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_turn as turn


class TurnTest(unittest.TestCase):
    def test_exact(self):
        turn.verify()

    def test_one_cell(self):
        x, y = (turn.board(b, 0x123, 24) for b in range(2))
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b],
                         [-14])

    def test_both_orders(self):
        for i, word in enumerate(turn.CODE):
            c = i // 8
            runs = [turn.replay(b, word | 0x204a0, 96, 12)[1] for b in range(2)]
            for j in range(0, 12, 2):
                for b, run in enumerate(runs):
                    self.assertEqual((run[j].phase, run[j+1].phase), (b, 1-b))
                    self.assertEqual((run[j].tag, run[j+1].tag), (c, c))
            self.assertEqual((runs[1][2].quotient-runs[0][2].quotient) % 8, 2)

    def test_python(self):
        for b in range(2):
            args = (b, 0x35221, 37, 5)
            self.assertEqual(turn.replay(*args)[1], turn.replay(*args, backend="python")[1])

    def test_high_bit(self):
        for b in range(2):
            a, d = (turn.replay(b, word, 77, 200)[1] for word in (1, 1 | (1 << 75)))
            for x, y in zip(a, d):
                self.assertEqual((x.raw ^ y.raw) & ((1 << 76)-1), 1 << 75)

    def test_parallel_outputs(self):
        for b in range(2):
            for c in range(2):
                for p in range(2):
                    _, trace = turn.logic(b, c, p, 7)
                    self.assertEqual(len(trace), 14)

    def test_bounds(self):
        for args in ((2, 0, 5), (1, -1, 6), (0, 32, 5), (0, 1, 4)):
            with self.assertRaises(ValueError):
                turn.board(*args)
        with self.assertRaises(ValueError):
            turn.replay(beats=0)
