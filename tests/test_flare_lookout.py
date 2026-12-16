import unittest

from flare_lookout import STATES, board, replay


class Lookout(unittest.TestCase):
    def test_contact(self):
        self.assertEqual(replay(14, 1)[1:], ([14], 11, (215, 216)))
        self.assertEqual(replay(6, 21)[2:], (231, (435, 436)))
        self.assertEqual(replay(6, 20)[2:], (None, (None, None)))
        self.assertEqual(replay(0x6491f1526, 180)[2:], (1859, (2063, 2064)))

    def test_open_boundary(self):
        for r in ("0", "1", "00101"):
            for s in STATES:
                for y in range(8):
                    replay(16*y+s, 5, right=r)

    def test_scalar(self):
        self.assertEqual(replay(30, 3)[1:], replay(30, 3, "python")[1:])

    def test_required_prefix(self):
        for i in range(16):
            if i not in STATES:
                with self.assertRaises(ValueError):
                    board(i)
