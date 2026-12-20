import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_printer import (
    EXIT, FEED, SEED, Printer, State, block, digits, replay, run,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class PrinterTest(unittest.TestCase):
    def test_local(self):
        p, q = digits(FEED), digits(EXIT)
        self.assertEqual(drive(p, (0,)), (p, (0,)))
        self.assertEqual(drive(p, (1,)), (p, (0, 1)))
        self.assertEqual(drive(p, digits(SEED)), (q, digits('001'+SEED)))

    def test_every_prefix(self):
        after = State(4, (0, 3, 4))
        raw, root = Printer().install([0, 4], 4, after)
        ages = [0, 4]
        for n in range(5):
            state = run(raw, root, n*9).state
            old = digits(block(ages)+SEED)
            self.assertEqual(state.ones[:len(old)], old)
            if n == 4:
                self.assertEqual(state, State(4, old+after.ones))
            else:
                self.assertEqual(state.write, 0)
            ages = [a+1 for a in ages]+[2]

    def test_longer(self):
        for n in (1, 2, 7):
            out = replay([], n)
            self.assertEqual(out.state, State(0, digits(block(range(n+1, 1, -1))+SEED)))
        sample = replay([0, 4], 3)
        self.assertEqual(sample[:3], (35200, 27, 624889))
        self.assertEqual(sample.state, State(0, digits(block([3, 7, 4, 3, 2])+SEED)))

    def test_input(self):
        for bad in (([0, -1], 1), ([], 0), ([], 1, State(5, ())), ([], 1, State(1, (5,)))):
            with self.assertRaises(ValueError):
                replay(*bad)


if __name__ == '__main__':
    unittest.main()
