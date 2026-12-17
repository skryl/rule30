import unittest

from research.moving_reel.march.moving_reel_march import install, replay


class MarchTest(unittest.TestCase):
    def test_one_initial_cell(self):
        x = install(0, 16)
        y = install(1, 16)
        self.assertEqual([i for i in range(x.start, 12) if x[i] != y[i]], [3])

    def test_native(self):
        for b in (0, 1):
            trial = replay(b, 512)
            self.assertEqual(trial.history, str(b)*513)
            self.assertEqual(trial.site, 3-13*512)

    def test_unrestricted_tail(self):
        for b in (0, 1):
            for tail in ("1", "0011", "0100011"):
                self.assertEqual(replay(b, 10, tail=tail).history, str(b)*11)

    def test_raise_at_handoff(self):
        for k in (0, 5, 6):
            self.assertEqual(replay(0, 7, edit=k).history, "0"*(k+1)+"1"*(7-k))
