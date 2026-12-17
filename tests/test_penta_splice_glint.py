from itertools import product
from unittest import TestCase

from research.penta.splice_glint.penta_splice_glint import compare, raw, sense, verify


class SpliceGlintTests(TestCase):
    def test_only_five_sites(self):
        for v in range(32):
            step, alarm = sense(v, 0)
            self.assertIn(step, (0, -1))
            self.assertEqual(alarm, v == 18)
            shifted, other = sense(0xFF00 | (v << 3) | 7, 3)
            self.assertEqual((shifted, other), (step+3, alarm))

    def test_genuine_decoy(self):
        quiet = verify([(0, 0)], 0, 1)
        alert = verify([(1, 0)], 1, 1)
        self.assertEqual(quiet[2], [(26, -14, 0, 0, 18)])
        self.assertEqual(alert[2], [(26, -12, 1, 1, 18)])
        self.assertEqual(quiet[0], [])
        self.assertEqual(alert[0], [26])

    def test_every_path(self):
        paths = set()
        for p, b, e, d in product(range(2), repeat=4):
            program = [(p, b), (1-p, e)]
            for f in [None, 0]:
                _, _, probes, path = raw(program, d, 2, f, east="1101001"*16)
                self.assertEqual(probes[0][2:4], (p, (b | d) ^ (f == 0)))
                paths.add(tuple(path[:65]))
                self.assertEqual(path[65], -32)
        self.assertEqual(len(paths), 6)

    def test_repetition(self):
        for n in [0, 1, 4]:
            hits, _, _ = compare(n, 3)
            self.assertEqual(hits, [195*(n+k)+156 for k in range(3)])
