import unittest

from research.forward_loom_braid.bridge.forward_loom_braid_bridge import replay, seed


class TestBraidBridge(unittest.TestCase):
    def test_all_operands_and_edits(self):
        for f in range(16):
            for a in (0, 1):
                for b in (0, 1):
                    for flip in (False, True):
                        with self.subTest(f=f, a=a, b=b, flip=flip):
                            t = replay(f, a, b, "001", flip=flip)
                            self.assertEqual(t.output, f >> (2*a+b) & 1)
                            self.assertEqual(t.held, t.output ^ int(flip))
                            self.assertEqual(t.phase, 1-t.held)
                            self.assertEqual(t.gap, 120 if t.held else None)
                            self.assertEqual(t.writes, 0 if t.held else 2)

    def test_raw_switches(self):
        for f in range(16):
            base = seed(f, 0, 0, "")
            x = seed(f, 1, 1, "")
            self.assertEqual(len(x.left), 155)
            self.assertEqual((x.left, x.right), (base.left, "0"))
            self.assertEqual([x.start+j for j, pair in enumerate(zip(base.data, x.data))
                              if pair[0] != pair[1]], [23, 31])

    def test_named(self):
        t = replay(7, 1, 1, "0000111")
        u = replay(7, 1, 1, "0000111", flip=True)
        self.assertEqual((t.gap, t.writes), (None, 4))
        self.assertEqual((u.gap, u.miss, u.mark), (160, 161, 421))

    def test_empty_suffix(self):
        for a in (0, 1):
            t = replay(12, a, 1, "", backend="python")
            self.assertEqual(t.gap, 80 if a else None)

    def test_nonuniform(self):
        t = replay(6, 1, 1, "11001")
        self.assertEqual((t.writes, t.gap), (4, None))
        t = replay(6, 1, 1, "1101")
        self.assertEqual((t.writes, t.gap), (2, 140))


if __name__ == "__main__":
    unittest.main()
