"""Physical observations of the command, conditional write and reread."""

import itertools
import random
import unittest

from research.general.orbits.orbits import cone, sample
from research.quad.transfer import quad_transfer as t
from research.general.rule30.rule30 import Row


class TransferTests(unittest.TestCase):
    def test_fixed_backgrounds(self):
        base = t.initial('', 0, 0)
        self.assertEqual((len(base.left), len(base.right)), (46920, 372))
        for n in (1, 3, 8, 47):
            row = t.initial('110'*n, 1, 1, '0110101')
            self.assertEqual(cone(row, -120000, row.start), cone(base, -120000, row.start))
            self.assertEqual(cone(row, 510+372*7, 10000), cone(base, 510+372*7, 10000))
        with self.assertRaises(ValueError):
            t.initial('10', 1, 1)

    def test_separate_regions(self):
        for r in range(46):
            for p, d in itertools.product((0, 1), repeat=2):
                a = t.stage(p, d, r)
                self.assertEqual(a[:-255], t.stage(1-p, d, r)[:-255])
                self.assertEqual(a[-255:], t.stage(p, 1-d, r)[-255:])
                self.assertEqual(len(a), t.SPAN[d])

    def test_unedited_scan(self):
        jobs = [''.join(bits) for bits in itertools.product('01', repeat=3)]
        for a, b in itertools.product((0, 1), repeat=2):
            program = ''.join(jobs)
            _, writes = t.replay(program, a, b, 10, '100100011')
            expected = ''
            for job in jobs + ['000', '000']:
                p, d, u = map(int, job)
                expected += str(d ^ (a & b & (1-p)))
                expected += str((1-d) ^ (a & b & (1-u)))
            self.assertEqual(writes, expected)

    def test_token_robustness(self):
        rng = random.Random(4469)
        for p, d in itertools.product((0, 1), repeat=2):
            for _ in range(3):
                upper = t.word(rng.getrandbits(900), 900)
                low = t.word(rng.getrandbits(52), 52)
                x = Row(t.stage(p, d, 0)+t.TOKEN+upper, left=low)
                at = t.TICKS[d]
                w = t.SPAN[d]
                windows = [(197, 197, w-255),
                           (204, 204+w-256, 1),
                           (at, at, 23)]
                self.assertEqual(sample(x, windows)[1],
                                 [t.stage(0, d, 197 % 46)[:-255], str(d ^ (1-p)), t.TOKEN])

    def test_interventions(self):
        # Independent diagnostic runs. The autonomous tests above have no flips.
        for q, p, d in itertools.product((0, 1), repeat=3):
            x = t.initial(f'{p}{d}1', 1, q)
            out = d ^ (q & (1-p))
            v = 1 - (p & q)
            windows = [(592, 85, 1), (594, 83, 3), (595, 84, 1), (596, 83, 1)]
            data = 1 ^ d ^ q
            for flip, choice, write in [(None, v, out),
                                        ((590, 87), v ^ q, out ^ q),
                                        ((592, 85), v, 1-out),
                                        ((595, 84), v, out)]:
                decision = 1-v if flip == (592, 85) else choice
                last = 1-write if flip == (595, 84) else write
                self.assertEqual(sample(x, windows, flip=flip)[1],
                                 [str(choice), f'{data}0{decision}', str(write), str(1-(d | last))])


if __name__ == '__main__':
    unittest.main()
