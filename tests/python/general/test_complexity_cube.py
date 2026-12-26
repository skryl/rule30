"""Literal control sites, fixed alarms and the recurring controlled flips."""

from itertools import combinations, product
from unittest import TestCase, skipUnless

from research.general.complexity import cube
from research.general.orbits.orbits import EXE, cone


class CubeTest(TestCase):
    def test_projection(self):
        masks = cube.MASKS
        self.assertEqual(list(map(int.bit_count, masks)), [6, 6, 5, 3])
        self.assertTrue(all(not (x & y) for x, y in combinations(masks, 2)))
        for bits in product(range(2), repeat=4):
            value = int(cube.block(*bits)[::-1], 2)
            for i, mask in enumerate(masks):
                alt = list(bits)
                alt[i] ^= 1
                self.assertEqual(int(cube.block(*alt)[::-1], 2) ^ value, mask)

    def test_one_wave(self):
        idle = cube.tape([])
        for k in (0, 1, 2**80):
            x = cube.board(1, 1, 1, 1, k)
            self.assertEqual(x.start, -75-cube.STRIDE*k)
            self.assertEqual(cone(x, x.start-98, x.start+154),
                             cone(idle, x.start-98, x.start+154))

    def test_tape(self):
        ops = [(1, 0, 1, 0), (1, 1, 1, 1), (0, 1, 1, 0)]
        tape = cube.tape(ops, 1)
        self.assertEqual(len(tape.data), 2*cube.STRIDE+cube.WIDTH)
        for k, op in enumerate(ops, 1):
            x = cube.board(*op, k)
            self.assertEqual(cone(tape, x.start-1000, x.start+1000),
                             cone(x, x.start-1000, x.start+1000))

    def test_schedule(self):
        self.assertEqual(len(set(cube.DELAY)), 256)
        self.assertEqual((cube.DELAY[0], cube.DELAY[128], max(cube.DELAY)), (0, 82, 1502))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            cube.board(0, 0, 1, 1, -1)
        with self.assertRaises(ValueError):
            cube.tape([], -1)
        with self.assertRaises(ValueError):
            cube.block(1, 1, 1, 2)

    @skipUnless(EXE.is_file(), 'build orbit_fast')
    def test_physical(self):
        self.assertEqual(cube.replay()[1], 16)
