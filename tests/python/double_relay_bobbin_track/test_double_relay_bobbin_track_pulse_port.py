from itertools import product
from unittest import TestCase

from research.double_relay_bobbin_track.pulse_port.double_relay_bobbin_track_pulse_port import (
    Visit, beats, board, experiment, replay, visits,
)
from research.forward_loom.b75_pulse.forward_loom_b75_pulse import VALID, board as pulse


class PortTests(TestCase):
    def test_initial_pair(self):
        self.assertEqual([j for j in range(-100, 200) if board(0)[j] != board(1)[j]], [5])
        self.assertEqual(replay(0)[0][:3], [Visit(0, 0), Visit(24, 1), Visit(64, 1)])
        self.assertEqual(replay(1)[0][:3], [Visit(0, 1), Visit(16, 0), Visit(32, 1)])

    def test_two_interventions(self):
        second_gaps = [16, 40, 16, 24, 8, 64, 16, 16]
        for a, b, c in product((0, 1), repeat=3):
            for tail in ("0", "1", "101101"):
                col, gates = experiment(board(a, tail), 128, f"{b}{c}")
                d = 16 if b else 24
                g = second_gaps[4*a + 2*b + c]
                self.assertEqual(gates[:2], [(3, a, b), (d+3, 1-b, c)])
                self.assertEqual(visits(col)[:3], [
                    Visit(0, b), Visit(d, c), Visit(d+g, int(a or not b or c)),
                ])
                self.assertEqual(beats(col)[0][0], 15 if b else 7)
                self.assertIn((d-1, 16 if c else 8), beats(col))

    def test_unclocked(self):
        for value in VALID:
            for tail in ("0", "101"):
                row = pulse(value, right=tail)
                col, _ = experiment(row, 200)
                windows = list(row.cone(1, 5, 200))
                self.assertEqual(col, "".join(str(w[1]) for w in windows))
                self.assertEqual(visits(col), [
                    Visit(i, w[4]) for i, w in enumerate(windows[:-5])
                    if i % 8 == 0 and w[:4] == (1, 1, 0, 0)
                ])
                for start in (0, 1, 7, 11, 39, 88, 125):
                    clock = beats(col[start:])
                    self.assertLessEqual(clock[0][0], 15)
                    for (t, gap), (u, _) in zip(clock, clock[1:]):
                        self.assertEqual(u-t, gap)

    def test_many_contacts(self):
        for a in (0, 1):
            measured, clock = replay(a, ticks=3000, force="10001"*16)
            self.assertGreater(len(clock), 200)
            self.assertGreater(len(measured), 10)
            self.assertEqual({d for _, d in clock}, {8, 16})

    def test_errors(self):
        with self.assertRaises(ValueError):
            board(2)
        with self.assertRaises(ValueError):
            replay(ticks=-1)
        with self.assertRaises(ValueError):
            replay(force="2")
