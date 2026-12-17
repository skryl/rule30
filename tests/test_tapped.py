import unittest

from research.general.tapped import interleave
from research.general.orbits.orbits import sample
from research.general.ruler.ruler import SEED
from research.general.tapped.tapped import Controller, simultaneous


class TestInterleave(unittest.TestCase):
    def test_all(self):
        rows = list(interleave.run(interleave.CONTROL, 0, 0))
        self.assertEqual(len({r[1:3] for r in rows}), 16)
        for (_, x, y, _), (_, nx, ny, _) in zip(rows, rows[1:]):
            self.assertEqual(nx, (x + (-1 if x % 2 == 0 and y % 2 else 1)) % 4)
            self.assertEqual(ny, [y-1, -y, y+1, y][x] % 4)

    def test_cross(self):
        for t, a, b, c in interleave.compare(2):
            self.assertEqual(t % 16384, 3072)
            self.assertEqual((a, b, c), ((1, 2), (3, 3), (3, 0)))


class TestTapped(unittest.TestCase):
    def test_raw(self):
        board = Controller(1, 12)
        xs = [~d for d in board.rail.depths[1:5]]
        windows = [(board.time(k), board.time(k)+offset, 1)
                   for k in range(17) for offset in xs]
        _, result = sample(SEED, windows, "auto")
        self.assertEqual([int(z) for z in result], [z for b in board.bits[:17] for z in b])

    def test_scales(self):
        for i in range(4):
            for start in (0, 36):
                b = Controller(i, start, 3)
                self.assertEqual(len(set(b.values[:16])), 16)
                self.assertEqual(b.values[0], b.values[16])
                b.feedback()
                b.high()
                for y in (0, 2):
                    _, shift, _, at = b.route(y)
                    self.assertEqual(shift % 2, 1)
                    self.assertEqual(set(at), {1, 2, 3})

    def test_example(self):
        b = Controller(0, 0, 5)
        self.assertEqual(b.program, 0xf17)
        self.assertEqual(b.values[3:5], [(0, 0), (3, 3)])
        self.assertEqual(b.route(), (1536, 3, [-14, -13, -9, -7, -6],
                                     {1: 4608, 2: 4608, 3: 7680, 4: 4608, 5: 4608}))
        self.assertEqual(len(list(b.replica())), 17)

    def test_six(self):
        b = Controller(0, 36, 6)
        self.assertEqual(b.program, 0xfb1)
        self.assertEqual(b.high(), ([-4], 420, (0, 1), (2, 1), (1, 0), (3, 2)))
        self.assertEqual(b.feedback(), ([-2], 1188, (0, 2), (0, 1), (3, 1), (1, 0)))
        self.assertEqual(b.route(), (4260, 71, [-6],
                                     {1: 7332, 2: 13476, 3: 7332,
                                      4: 7332, 5: 10404, 6: 10404}))

    def test_simultaneous(self):
        tick, chosen = simultaneous([(0, 0), (3, 1)])
        self.assertEqual(tick, 93312)
        self.assertEqual([op for _, op, _ in chosen], [0xf17, 0x29b])
