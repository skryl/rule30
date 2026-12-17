import unittest

from research.compass.write import compass_write as wr


class WriteTest(unittest.TestCase):
    def test_table(self):
        for k, word in enumerate(wr.TABLE):
            for i in range(4):
                state = wr.start(word)
                for command in f'{i:02b}':
                    state, _, stored = wr.write(state, command)
                    self.assertEqual(stored, int(command))
                self.assertEqual(wr.write(state, 'S')[2], (k >> i) & 1)

    def test_fixed_tails(self):
        # Table 12 copies the first write while the second write is zero.
        p = '10S'
        patch = wr.prepare(p, True)
        bound = 340+65850*len(p)
        self.assertLessEqual(len(patch), bound)
        self.assertNotEqual(patch[-1], wr.stock(-len(patch)))
        cropped = wr.prepare(p)
        extended = patch + bytes(wr.stock(-1-i) for i in range(len(patch), len(cropped)))
        self.assertEqual(cropped, extended[:len(cropped)])
        w = wr.TABLE[12]
        self.assertEqual(wr.seed(w, p, True)[1] >> (len(patch)+202), w)
        result = wr.replay(w, p, True)
        self.assertEqual([r.stored for r in result], [1, 0, 1])
        self.assertEqual(result, wr.replay(w, p))

    def test_unchanged_continuation(self):
        x, y = wr.seed(17, '11S'), wr.seed(17, '11I')
        self.assertEqual(x[0], y[0])
        x1 = wr.evolve(x[1], 6221)
        y1 = wr.evolve(y[1], 6221)
        self.assertEqual(x1 ^ y1, 1 << (x[0]+296-6221))
        self.assertEqual([r.stored for r in wr.replay(17, '11S')], [1, 1, 0])
        self.assertEqual([r.stored for r in wr.replay(17, '11I')], [1, 1, 1])

    def test_invert_midway(self):
        x, y = wr.seed(11, 'SIS0'), wr.seed(11, 'SSS0')
        self.assertEqual(x[0], y[0])
        self.assertEqual(wr.evolve(x[1], 3587) ^ wr.evolve(y[1], 3587),
                         1 << (x[0]+296-3587))


if __name__ == '__main__':
    unittest.main()
