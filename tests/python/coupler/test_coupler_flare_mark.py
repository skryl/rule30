import unittest

from research.coupler.flare_mark.coupler_flare_mark import board, launches, patch, replay, word


class FlareMarkTests(unittest.TestCase):
    def test_two_rows(self):
        x, y = board(1), board(0)
        self.assertEqual((len(x.data), len(x.left), x.right), (27, 143, "0"))
        self.assertEqual(patch(1) ^ patch(0), 1 << 21)
        self.assertEqual([i for i in range(-200, 200) if x[i] != y[i]], [30])
        self.assertEqual(x.data[24:] + x.right, "0110")

    def test_launches(self):
        self.assertEqual(launches(0), ((0, "0"), (6, "")))
        self.assertEqual(launches(1, 3), ((0, "1"), (170, "0110"),
                                          (182, "110"), (2878, "100110")))

    def test_ordinary(self):
        for n in (0, 1, 4):
            self.assertEqual(replay(0, links=n).starts, ())
            z = replay(1, links=n)
            self.assertEqual(z.starts, (20, 1230))
            self.assertEqual(z.pair_end, 1260+26*n)
            self.assertEqual(z.first_word, 1261+26*n)

    def test_whole_word(self):
        seen = {}
        for fault in range(16):
            r = replay(1, fault, 2)
            self.assertEqual(r.starts, (20, r.catch))
            self.assertEqual(r.pair_end, r.catch+82)
            self.assertEqual(r.first_word, r.pair_end+1)
            seen[word(fault)] = r.catch
        self.assertEqual(len(seen), 16)
        self.assertEqual(seen["1110"], 1571)
        self.assertEqual([w for w, t in seen.items() if t == 1230], ["0110"])

    def test_bad_input(self):
        for call, args in ((board, (2,)), (board, (0, -1)), (word, (16,)), (replay, (0, 1))):
            with self.assertRaises(ValueError):
                call(*args)


if __name__ == "__main__":
    unittest.main()
