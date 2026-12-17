import unittest

from research.coupler.stripe.coupler_stripe import WORDS, launch, previous, replay


class RetreatTests(unittest.TestCase):
    def test_inverse(self):
        self.assertEqual([previous(0xf1, 10, q) % 1024 for q in range(4)],
                         [0xf1, 0x171, 0x171, 0x171])
        self.assertEqual([previous(0x171, 10, q) % 1024 for q in range(4)],
                         [0xf1]*4)

    def test_prefix(self):
        for t in range(16):
            x = launch(t)
            self.assertEqual(len(x.data), 3*t+15)
            self.assertIn(int(x.data[:10][::-1], 2), WORDS)
            self.assertEqual(x[0], 1)
            for j in range(8):
                self.assertEqual(x[-j-1], (j+1) % 2)
                self.assertEqual(x[len(x.data)+j], (len(x.data)+j) % 2)

    def test_motion(self):
        for t in (0, 1, 2, 3, 12, 37, 111):
            replay(t)
