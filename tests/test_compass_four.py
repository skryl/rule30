from unittest import TestCase

from research.compass.four import compass_four as four


class TestFour(TestCase):
    def test_complete_replay(self):
        self.assertEqual(four.check_all(), 524288)

    def test_keys(self):
        count16 = 0
        for key in range(four.KEYS):
            table = [four.step(key, x) for x in range(16)]
            self.assertEqual(sorted(table), list(range(16)))
            self.assertEqual(four.compile_table(table), key)
            half = table
            for _ in range(3):
                half = [half[t] for t in half]
            self.assertEqual([half[t] for t in half], list(range(16)))
            count16 += half[0] != 0
        self.assertEqual(count16, 2048)

    def test_trigger_bits(self):
        key = four.COUNTER
        seed = four.state(key, 8)
        self.assertEqual(seed[:6], "001001")
        self.assertEqual(int(seed[6:][::-1], 2), 0x41048C710CEA)
        for i, pos in enumerate(four.RAYS):
            changed = four.state(key, 8 ^ (8 >> i))
            self.assertEqual([j for j in range(54) if changed[j] != seed[j]], [pos])

    def test_physical(self):
        for key, x in ((0, 15), (four.COUNTER, 8), (0x7fff, 3), (0x6280, 0)):
            seen = [s for _, s, _ in four.run(key, x, count=32)]
            self.assertEqual(seen[:17], seen[16:])
            if key == four.COUNTER:
                self.assertEqual(len(set(seen)), 16)

    def test_rejections(self):
        # One non-invertible table and one permutation in the wrong order.
        for table in ([0] * 16, [x ^ ((x & 1) << 3) for x in range(16)],
                      list(range(17)), list(range(15))):
            with self.assertRaises(ValueError):
                four.compile_table(table)
        for args in ((-1, 3), (32768, 4), (0, 16)):
            for op in (four.state, four.step):
                with self.assertRaises(ValueError):
                    op(*args)
