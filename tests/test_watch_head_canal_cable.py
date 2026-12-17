import unittest

from research.watch_head_canal.cable.watch_head_canal_cable import ambient, emit, replay


class CableTests(unittest.TestCase):
    def test_temporal_period(self):
        for t in range(4):
            self.assertEqual(ambient(t, 0), 0)
            for j in range(28):
                self.assertEqual(
                    ambient(t+1, j),
                    ambient(t, j-2) ^ (ambient(t, j-1) | ambient(t, j)),
                )

    def test_all_small_seeds(self):
        for u in (4, 8, 12):
            for seed in range(64):
                packet = emit(seed, u)
                self.assertEqual(replay(seed, u, 12*u), (packet.pulse,)*(11*u+1))
                self.assertEqual(packet.pulse ^ emit(seed ^ 1, u).pulse, 1)

    def test_edit_in_every_phase(self):
        for seed in (0x583C, 0x583D):
            p = emit(seed, 12).pulse
            for edit in (12, 13, 14, 15, 127, 128):
                self.assertEqual(
                    replay(seed, 12, 128, edit),
                    (p,)*(edit-12)+(1-p,)*(129-edit),
                )

    def test_parameters(self):
        for u in (0, 3, -4):
            with self.assertRaises(ValueError):
                emit(0, u)
        with self.assertRaises(ValueError):
            replay(0, 4, 5, 3)
