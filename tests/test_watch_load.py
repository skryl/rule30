import unittest

from research.watch.load import watch_load as load


class Loading(unittest.TestCase):
    def test_gate_table(self):
        for route in load.ROUTES:
            self.assertEqual(len(load.plan(route)), 206)
        for word in (0, (1 << 2400) | 0xACE):
            for g in range(16):
                for i in range(4):
                    a, b = i & 1, i >> 1
                    bits = load.plan(load.block(g, a, b))
                    self.assertEqual(len(bits), 2900)
                    x = word << 1
                    for t, c in enumerate(bits):
                        if t == 2694:
                            self.assertEqual(x & 0xffffffff, 0xaaaaaaa4)
                            for k, addr in enumerate(load.ADDRESSES):
                                self.assertEqual(x >> (addr - 1) & 1, k >> i & 1)
                        self.assertTrue(c or not (x & 1))
                        x = load.tick(c, x)
                    self.assertTrue(load.locked(x >> 1))
                    self.assertEqual(x & 3, 2 * (g >> i & 1))
                    if word:
                        self.assertEqual((x >> 1).bit_length(), word.bit_length() + 2900)

    def test_write_back(self):
        hit = load.replay([(6, 1, 1), "1", "?"], 0)
        self.assertEqual(hit.first, 3001)
        silent = load.replay([(6, 0, 1), "1", "?"], 0xAAFF)
        self.assertIsNotNone(silent.stable)
        self.assertEqual(silent.visits[4][0], 2900)
        self.assertEqual(silent.visits[4][2] & 1, 1)
        self.assertEqual(silent.visits[5][2] & 1, 0)

    def test_chain(self):
        tasks = [(6, 1, 0), "1", "?", (8, 1, 1), "?"]
        r = load.replay(tasks)
        self.assertEqual(r.first, 6001)
        self.assertEqual([t for t, name, _ in r.visits if name == "archive"], [2694, 5794])
        self.assertEqual(r.visits[-1][2].bit_length(), 6000 + load.INITIAL.bit_length())

    def test_validation(self):
        for args in ((16, 0, 0), (0, 0, -1), (0, 2, 0)):
            with self.assertRaises(ValueError):
                load.block(*args)
        for tasks in ([], ["0"], ["*"]):
            with self.assertRaises(ValueError):
                load.replay(tasks, word=0)


if __name__ == "__main__":
    unittest.main()
