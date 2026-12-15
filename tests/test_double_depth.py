from unittest import TestCase

from double_counter import State
from double_depth import HEADER, PERIOD, decode, evolve, install
from double_port import sweep
from rule30 import Row


class DoubleDepthTest(TestCase):
    limit = 1 << 24

    def test_ordinary_evolution(self):
        # The packed implementation keeps the entire blank-tail patch.
        for s in (State(0, 0, 0), State(0, 4, 4), State(0, 0, 0, 0)):
            word = install(s, limit=self.limit)
            actual = evolve(word)
            row = list(Row(word).cone(-64, len(word)+63, 64))[-1]
            self.assertEqual(actual, "".join(map(str, row)))
            self.assertEqual(decode(actual, limit=self.limit), s.advance())

    def test_signed(self):
        for s in (State(0, 4, 4), State(15, -8, -3), State(0, 0, 0, 0)):
            word = install(s, limit=self.limit)
            self.assertEqual(decode(word, limit=self.limit), s)
            curr = evolve(word, 64*80)
            for padding in (0, 9287):
                self.assertEqual(decode("0"*padding + curr, limit=self.limit), s.at(80))

    def test_joint_zero_and_aliases(self):
        s = State(0, 0, 1)
        word = install(s, limit=self.limit)
        for n, alarm in ((0, 1), (1, 3), (2, 2), (4, 0), (65, 0), (257, 0)):
            curr = evolve(word, 64*n)
            got = decode(curr, limit=self.limit)
            self.assertEqual(got, s.at(n))
            self.assertEqual(got.tag(), alarm)
            if n % 64 == 1:
                self.assertEqual(curr[-HEADER:], evolve(word)[-HEADER:])

    def test_record_from_direct_periods(self):
        # A separate slow construction by testing each whole period.
        s = State(0, 0, 0)
        x = s.port(wide=True)
        p = PERIOD
        for bit in (0, 0, 0, 1):
            while sweep(2*x, p) != 2*x:
                self.assertEqual(sweep(2*x, p), 2*x+1)
                x *= 2
                p *= 2
            x = 2*x + bit
        self.assertEqual(install(s, limit=self.limit), f"{x:b}"[::-1])

    def test_modular(self):
        # Small temporal periods for five independent mask examples.
        for k, c, m in ((0, 3, 26804), (1, 6, 12413), (2, 9, 50088),
                        (3, 24, 36607), (4, 52, 10555)):
            s = State(0, 0, c, m).at(17)
            word = install(s, k, limit=self.limit)
            self.assertEqual(decode(word, k, limit=self.limit), s.residue(k))
            n = (64 << k) + 3
            curr = evolve(word, 64*n)
            self.assertEqual(decode(curr, k, limit=self.limit), s.at(n).residue(k))

    def test_precision_independent_seed(self):
        s = State(0, 0, 3, 26804)
        word = install(s, 0, limit=self.limit)
        n = 407
        curr = evolve(word, 64*n)
        for k in range(6):
            self.assertEqual(decode(curr, k, limit=self.limit), s.at(n).residue(k))

    def test_untouched_payload(self):
        s = State(11, -123456, 987653, 26804)
        k = 0
        size = HEADER + 3*(19+k) + (8192 << k)
        word = install(s, k, limit=self.limit)
        word = "101011" + word.rjust(size, "0")
        curr = evolve(word, 64*69)
        self.assertEqual(decode(curr[-size:], k, limit=self.limit), s.at(69).residue(k))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            decode("10")
        with self.assertRaises(ValueError):
            install(State(0, 0, 0), -1)
        with self.assertRaises(OverflowError):
            install(State(0, 0, 0), limit=PERIOD)
