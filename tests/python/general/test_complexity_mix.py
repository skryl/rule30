from itertools import product
from random import Random
from unittest import TestCase, skipUnless

from research.general.complexity import merge, mix
from research.general.orbits.orbits import EXE


class MixTest(TestCase):
    def test_masks(self):
        rng = Random(304)
        for n in range(1, 20):
            v = [rng.randrange(1, 1 << n) for _ in range(200)]
            for r, m in enumerate(mix.masks(v, 9), 1):
                v = [u for u in v if (u & m).bit_count() % 2 == 0]
                self.assertLessEqual(len(v)*(1 << r), 200)
        with self.assertRaises(ValueError):
            mix.half([0])

    def test_all_graphs(self):
        for n in (1, 2, 3, 4):
            plans = [mix.compile_layout(n, x, z) for x, z in
                     (product(range(n), repeat=2) if n < 4 else [(0, 3)])]
            for board in plans:
                self.assertLessEqual(len(board.trials), n*n+1)
                for graph in range(1 << (n*n)):
                    self.assertEqual(any(board.lanes(graph)),
                                     mix.path(n, board.x, board.z, graph) is not None)

    def test_second_trial(self):
        board = mix.compile_layout(4, 0, 3)
        self.assertTrue(any(not a and b for a, b in
                            (board.lanes(g) for g in range(1 << 16))))

    def test_fields(self):
        for n in (1, 2, 3):
            board = mix.compile_layout(n, 0, n-1)
            program = list(board.fields())
            self.assertEqual(12+sum(merge.duration(w) for _, w in program), board.time)
            self.assertEqual({p for p, word in program if "X" in word},
                             {p for p, _ in program if p >= 2})
            for g in range(min(1 << (n*n), 16)):
                values = board.values(g)
                state = 2
                for index, word in program:
                    for c in word:
                        state = merge.TABLE[c][values[index]][state]
                self.assertEqual(state == 2, any(board.lanes(g)))

    def test_cost(self):
        for d in (1, 5, 6, 8):
            n = 1 << d
            older = 12+122040*(4*n*n)**d
            self.assertEqual(mix.ticks(n) < older, n >= 64)
        with self.assertRaises(ValueError):
            mix.compile_layout(2, -1, 1)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_identity_path(self):
        board = mix.compile_layout(1, 0, 0)
        _, t, _, _, yes = merge.replay(list(board.fields()), board.values(0))
        self.assertEqual((t, yes), (board.time, 1))
