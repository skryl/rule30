import unittest

from research.forward_loom_braid.intake.forward_loom_braid_intake import replay, seed, west


class TestBraidIntake(unittest.TestCase):
    def test_same_west(self):
        p = west("001")
        self.assertEqual(len(p), 2387+310*4)
        for f in range(16):
            base = seed(f, 0, 0, "001")
            both = seed(f, 1, 1, "001")
            self.assertEqual(len(base.left), 155)
            self.assertEqual((base.data[:len(p)], base.start), (p, 1-len(p)))
            self.assertEqual([base.start+j for j, pair in enumerate(zip(base.data, both.data))
                              if pair[0] != pair[1]], [111, 119])

    def test_all_opcodes_edited_and_natural(self):
        for f in range(16):
            for a in (0, 1):
                for b in (0, 1):
                    for flip in (False, True):
                        with self.subTest(f=f, a=a, b=b, flip=flip):
                            tr = replay(f, a, b, "001", east="10111", right="101", flip=flip)
                            bit = f >> (2*a+b) & 1
                            held = bit ^ flip
                            self.assertEqual(tr.output, bit)
                            self.assertEqual(tr.copies, (held,)*4)
                            self.assertEqual(tr.phase, 1-held)
                            self.assertEqual(tr.gap, 214 if held else None)
                            self.assertEqual(tr.writes, 0 if held else 2)

    def test_prior_gates(self):
        for flip in (False, True):
            tr = replay(7, 1, 1, "0000111", before=[(6, 1), (8, 0)],
                        east="000111011011", right="11110", flip=flip)
            self.assertEqual((tr.start, tr.previous_gap, tr.operands), (24, 4, (0, 0)))
            self.assertEqual(tr.gap, None if flip else 278)
            self.assertEqual(tr.writes, 4 if flip else 0)

    def test_empty_suffix(self):
        for a in (0, 1):
            tr = replay(12, a, 1, "", right="1", backend="python")
            self.assertEqual(tr.gap, 174 if a else None)

    def test_mixed_suffix(self):
        tr = replay(6, 1, 1, "11001")
        self.assertEqual((tr.writes, tr.gap), (4, None))
        tr = replay(6, 1, 1, "1101")
        self.assertEqual((tr.writes, tr.gap), (2, 234))


if __name__ == "__main__":
    unittest.main()
