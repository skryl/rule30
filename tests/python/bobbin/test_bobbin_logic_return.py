from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return import (
    CELL, PORT, SWAP, page, program, replay,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan, send


class ReturnTests(TestCase):
    targets = State(1, ()), State(4, (0, 1, 3, 2, 4))

    def test_packets(self):
        for i, packet in enumerate(CELL):
            self.assertEqual(len(packet), 40)
            for swap in (False, True):
                w = tuple(map(int, packet.translate(SWAP) if swap else packet))
                for _ in range(5):
                    p, w = send(1, w)
                    self.assertEqual(p, 1)
                self.assertEqual(w, () if swap else (3-i,))

    def test_whole_tape_returns(self):
        w = page(*self.targets)
        for n in range(9):
            self.assertEqual(replay(w, n), (n*len(w), page(*self.targets, odd=n % 2)))

    def test_one_high_and_both_targets(self):
        for p in range(5):
            x = State(p, (p, 4, 3))
            y = State((3+p) % 5, (0, 1, 0, 1, 2))
            for i, target in enumerate((x, y)):
                w = page(x, y, odd=i)
                v = page(x, y, odd=i, pulse=True)
                self.assertEqual(len(v), len(w))
                self.assertEqual([j for j, pair in enumerate(zip(w, v))
                                  if pair[0] != pair[1]], [PORT])
                self.assertEqual(scan(*replay(v, 6)), target)

    def test_empty_programs(self):
        s = State(1, ())
        self.assertEqual(len(page(s, s)), 25)
        self.assertEqual(replay(page(s, s, pulse=True), 7)[1], '')

    def test_generated_launch(self):
        for n in range(6):
            w = program(*self.targets, n)
            self.assertTrue(w.endswith(page(*self.targets)))
            t, u = replay(w, n)
            launch = scan(t, u)
            self.assertEqual(launch.write, 0)
            self.assertEqual(launch.ones, (3,) + scan(0, page(*self.targets, n % 2)).ones)
            self.assertEqual(scan(*replay(w, n+6)), self.targets[n % 2])
        with self.assertRaises(ValueError):
            program(*self.targets, -1)
