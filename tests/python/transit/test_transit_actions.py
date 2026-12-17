import itertools
import random
import unittest

from research.transit.actions.transit_actions import action_bits, clock_bits, rank, recover, residue, scan, step, unrank


class TransitActionsTest(unittest.TestCase):
    def test_small_group(self):
        for m in range(5):
            todo = [tuple(range(1 << m))]
            seen = set(todo)
            for x in todo:
                for letter in range(3):
                    y = tuple(step(v, m, letter) for v in x)
                    if y not in seen:
                        todo.append(y)
                        seen.add(y)
            self.assertEqual(len(seen), 1 << action_bits(m))
            self.assertEqual(seen, {unrank(m, j) for j in range(len(seen))})
            self.assertEqual({rank(t) for t in seen}, set(range(len(seen))))

    def test_clock_and_codes(self):
        rng = random.Random(30)
        self.assertEqual(action_bits(13), 5470)
        for m in range(1, 10):
            for n in range(21):
                table = scan(m, [rng.randrange(3) for _ in range(n)])
                self.assertEqual(residue(table), n % (1 << clock_bits(m)))
                self.assertEqual(unrank(m, rank(table)), table)
                code = rng.getrandbits(action_bits(m))
                self.assertEqual(rank(unrank(m, code)), code)

    def test_control_recovery(self):
        for n in range(5):
            for word in itertools.product(range(3), repeat=n):
                self.assertEqual(recover(scan(2 * n, word), n), word)
        with self.assertRaises(ValueError):
            recover(scan(4, (1,)), 2)

    def test_one_scratch(self):
        no_space = [x ^ (8 if x & 7 == 7 else 0) for x in range(16)]
        with self.assertRaises(ValueError):
            rank(no_space)
        scratch = tuple(x ^ (16 if x & 7 == 7 else 0) for x in range(32))
        self.assertEqual(unrank(5, rank(scratch)), scratch)


if __name__ == "__main__":
    unittest.main()
