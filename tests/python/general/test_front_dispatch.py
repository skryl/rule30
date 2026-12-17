import unittest

from research.general.traveling_dispatch import front_dispatch as dispatch


class TravelingDispatch(unittest.TestCase):
    def test_all_options_and_later_reads(self):
        dispatch.check()

    def test_first_address_controls_the_next_read(self):
        word = (1, 1, 1)
        primary = list(dispatch.replay(word, 0))
        changed = list(dispatch.replay(word, 0, (0, 0, 1)))
        other = list(dispatch.replay(word, 0, (0, 1, 0)))
        self.assertEqual([r[-1] for r in primary], [1, 0, 1])
        self.assertEqual([r[-1] for r in changed], [0, 1, 0])
        self.assertEqual([r[-1] for r in other], [1, 0, 1])

    def test_patch(self):
        for n in range(5):
            width, w = dispatch.prepare((2,) * n, 1)
            self.assertEqual(width, 688+2954*n)
            self.assertLessEqual(w.bit_length(), width+763)
