from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime


class PrimeTest(TestCase):
    def test_five_state_updates(self):
        self.assertEqual(prime.check(), (
            ((1, 42), (2, 42), (3, 41), (4, 42), (0, 41)),
            ((2, 122), (1, 122), (3, 119), (0, 121), (4, 119))))
        widths = [sum(prime.FIELDS[int(q)][0] for q in word)
                  for word in (prime.X, prime.Y)]
        self.assertEqual(widths, [690, 2018])

    def test_clock_cocycle(self):
        for i, word in product(range(5), (prime.X, prime.Y)):
            left = prime.route(prime.X + word, i)
            j, first = prime.route(prime.X, i)
            k, last = prime.route(word, j)
            self.assertEqual(left, (k, first + last))

    def test_open_edge(self):
        # Compare the optimized cone cutoff with explicit legal suffixes.
        for width, raw in [(4, 9), (6, 36), (8, 165)]:
            for prior in tuple(prime._continuations())[::7]:
                forced = prime._open(width, raw, prior)
                states = {(raw, prior)}
                for q in forced:
                    self.assertEqual({prime._end(x, width) for x, _ in states}, {q})
                    states = {(prime._tick(x, (1 << width) - 1, t), u[1:] + (t,))
                              for x, u in states for t in prime._continuations()[u]}
                if len(forced) < 30:
                    self.assertGreater(len({prime._end(x, width) for x, _ in states}), 1)

    def test_group(self):
        start = tuple(range(5))
        words = [start]
        seen = {start}
        commands = [tuple(j for j, _ in table) for table in prime.check()]
        for word in words:
            for command in commands:
                result = tuple(command[i] for i in word)
                if result not in seen:
                    seen.add(result)
                    words.append(result)
        self.assertEqual(len(seen), 60)

    def test_validation(self):
        for word, i in (("9", 0), (prime.X, -1), ("abc", 1), (prime.Y, 5)):
            with self.assertRaises(ValueError):
                prime.route(word, i)
