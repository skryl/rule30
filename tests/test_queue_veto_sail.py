import unittest
from itertools import product

from research.general.orbits.orbits import EXE
from research.queue_veto.sail.queue_veto_sail import PAIRS, replay


class Sail(unittest.TestCase):
    def test_drains(self):
        exceptions = []
        for (a, b), (i, j) in product(PAIRS, PAIRS):
            p, q = a ^ i, b ^ j
            if (p, q) == (0, 1):
                continue
            _, reads, alarm, count = replay(a, b, 0, i, j)
            rank = 3+p+p*q
            self.assertEqual(len(reads), rank)
            self.assertEqual(count, 2*rank-1)
            self.assertEqual(reads[1:3], [(17, p), (65 if p else 33, q)])
            empty = 1+(2*rank << rank)
            if alarm < empty:
                exceptions.append((a, b, i, j, alarm, empty))
            else:
                self.assertGreater(alarm-5, empty)
        self.assertEqual(exceptions, [(1, 0, 0, 1, 200, 321)])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the million-tick readbacks")
    def test_survivors(self):
        for bit, (a, b) in product((0, 1), PAIRS):
            _, reads, alarm, count = replay(a, b, bit, a, 1-b)
            self.assertIsNone(alarm)
            self.assertEqual(count, 24)
            self.assertEqual([head for _, head in reads], [1, 0, 1, 1, 1, 1, 1, 0, bit])
            self.assertEqual(reads[-1], (1101825 if bit else 1105921, bit))


if __name__ == "__main__":
    unittest.main()
