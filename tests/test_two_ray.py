import itertools
import unittest

from research.general.rule30.rule30 import Row
from research.general.orbits.orbits import sample
from research.two_ray.overview.two_ray import EXAMPLE, State, advance, distances, gate, raw, replay, snapshot, sync


class RayTests(unittest.TestCase):
    def test_projection_and_real_cone(self):
        self.assertEqual(distances(6), (1, 3, 4, 6, 7, 9))
        times = [0, 2, 3, 15, 31, 39, 90, 231, 561, 870]
        _, rows = sample(Row("1", 14), [(t, t+14-distances(10)[-1], distances(10)[-1]+1)
                                         for t in times])
        for t, bits in zip(times, rows):
            self.assertEqual(int(bits, 2), snapshot(t, 10))

    def test_first(self):
        for n in range(1, 7):
            for t in (0, 11, 87):
                for word in itertools.product((0, 1), repeat=n):
                    answer = sync(t, word)
                    self.assertEqual(answer, next(k for k in range(t, t+(1 << n))
                                                  if raw(snapshot(k, n), n) == word))

    def test_three_real_inputs(self):
        words = list(itertools.product((0, 1), repeat=3))
        for x, y, sel in words:
            t = sync(0, (1, x, 1, sel, y, 0))
            bits = snapshot(t, 6)
            self.assertEqual(gate(bits), int(not (x if sel else y)))
            for a, b, op in words:
                changed = (bits & ~(8 | 128 | 64)) | a << 3 | b << 7 | op << 6
                # Translate to a real spatial row and check site 19 on the scalar backend.
                row = Row(format(changed, "010b"), 5)
                _, cells = sample(row, [(14, 19, 1)], "python")
                self.assertEqual(int(cells[0]), int(not (a if op else b)))

    def test_two_branches(self):
        path = list(replay(EXAMPLE, State(0, 2, 1), 10))
        self.assertEqual([t for t, _, _ in path],
                         [7263, 12567, 25695, 50045, 72293, 192637, 221245])
        self.assertEqual(path[-1][1], State(3, 0, 2))
        self.assertEqual(path[4][2], 1)
        self.assertEqual(path[5][2], 0)

    def test_growing_and_alternating(self):
        for axis in ("X", "Y"):
            start = State(0, 0, 0)
            cycle = (("dec"+axis, 0, 1), ("inc"+axis, 0))
            path = list(replay(cycle, start, 15))
            self.assertEqual([v for _, s, v in path if s.pc == 0], [1, 0]*5+[1])
            self.assertTrue(all(a[0]+14 < b[0] for a, b in zip(path, path[1:])))
            path = list(replay((("inc"+axis, 0),), start, 4))
            self.assertEqual(path[-1][1].x+path[-1][1].y, 4)
            # The nonhalting trace still has an unqualified high halt cell.
            t = path[0][0]
            u = snapshot(t, 7)
            self.assertEqual(raw(u, 7)[6], 0)
            self.assertEqual(raw(advance(u, 64, (1 << 16)-1), 7)[6], 1)

    def test_invalid(self):
        for table in ((), (("jmp", 0),), (("incX", 2),), (("halt", 0),)):
            with self.assertRaises(ValueError):
                list(replay(table, State(0, 0, 0), 2))
