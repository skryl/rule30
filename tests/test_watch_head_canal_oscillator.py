import unittest

from research.watch_head_canal.oscillator.watch_head_canal_oscillator import (
    Replay, assemble, pin, release, replay,
)


class OscillatorTests(unittest.TestCase):
    def test_receiver_independent(self):
        T = 256
        x, a = assemble(0x583C, 4, T, 0)
        y, b = assemble(0x583D, 4, T, 0)
        self.assertEqual((a, b), (0, 1))
        self.assertEqual((x ^ y) & ((1 << (pin(T)+T//2+1))-1), 0)

    def test_literal_runs(self):
        self.assertEqual(replay(0x583C), Replay(0, 0, None, None))
        self.assertEqual(replay(0x583D), Replay(1, 1, 25394, 25395))

    def test_one_cell_veto(self):
        for t in (4, 77, 120):
            self.assertEqual(replay(0x583D, flip=t), Replay(1, 0, None, None))

    def test_longer_receiver(self):
        T = 136
        self.assertEqual(
            replay(0x583C, T=T, flip=39), Replay(0, 1, release(T), release(T)+1)
        )

    def test_parameters(self):
        with self.assertRaises(ValueError):
            replay(0, T=116)
        with self.assertRaises(ValueError):
            replay(0, flip=121)
