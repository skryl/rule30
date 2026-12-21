from itertools import product
from os import getenv
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_release as indexed
from research.general.orbits.orbits import EXE


class Indexed(TestCase):
    def test_layout(self):
        base = indexed.receiver(2, 0, 0, 0)
        n = indexed.RAYS[2]
        self.assertEqual(base.base % 16, 0)
        self.assertEqual((base.row.left, base.row.right), ("0", "0"))
        self.assertEqual(len(base.row.data), base.wall+559+n+3)
        for d, y in product(range(2), repeat=2):
            board = indexed.receiver(2, 0, d, y)
            self.assertEqual(base.row.data[2:], board.row.data[2:])
            self.assertEqual(board.row.data[:2], f"{y}{d}")

    def test_classification(self):
        for table in product(range(2), repeat=4):
            result = indexed.orientation(table)
            if sum(table) % 2 == 0:
                self.assertIsNone(result)
            else:
                a, b, c = result
                for u, d in product(range(2), repeat=2):
                    self.assertEqual(c ^ ((u ^ a) & (d ^ b)), table[2*u+d])

    @skipUnless(EXE.is_file(), "build orbit_fast for the weighted formula")
    def test_half_adder(self):
        program = indexed.tally.compile_terms(())
        for d, b in product(range(2), repeat=2):
            _, j, r, x, y = indexed.replay(program, "z", {"z": b}, d, 0)
            self.assertEqual((j, r), (0, b))
            self.assertEqual((x >> 5) & 1, d)
            self.assertEqual((x >> 6) & 1, d ^ b)
            self.assertEqual(x >> 7, d & b)
            self.assertEqual(y >> 7, d ^ b)

    @skipUnless(EXE.is_file() and getenv("RULE30_PRIME_INDEXED") == "1",
                "set RULE30_PRIME_INDEXED=1 to replay the first three levels")
    def test_levels(self):
        for k in range(3):
            engine, n, outputs = indexed.verify(k)
            self.assertEqual(n, indexed.RAYS[k])
            self.assertGreaterEqual(len(outputs), 1+(k+3)//4)
            self.assertTrue(all(b[0]-a[0] == 2 for a, b in zip(outputs, outputs[1:])))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            indexed.receiver(-1, 0, 0, 1)
        with self.assertRaises(ValueError):
            indexed.receiver(0, 2, 0, 1)
