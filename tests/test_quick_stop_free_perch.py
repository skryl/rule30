import unittest

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import SEED
from research.quick_stop.free.quick_stop_free import LATE, install
from research.quick_stop.free_perch.quick_stop_free_perch import ESCAPE, INITIAL, SETTLE, Perch, matches, replay, validate


class PerchTests(unittest.TestCase):
    def test_cover(self):
        self.assertEqual(validate(), (31232, 2352, 2294, 402, 673, 24, 92, 0))

    def test_one_cell(self):
        self.assertEqual(ESCAPE ^ SETTLE, 1 << 60)
        self.assertEqual(replay(ESCAPE, 24, "python"),
                         Perch(("1010",)*3 + ("1000",), None, 164))
        self.assertEqual(replay(SETTLE, 24, "python"),
                         Perch(("1010",)*4, 99, None))

    def test_initial(self):
        _, rows = sample(install(INITIAL), [(t, 0, 28) for t in range(200)], "python")
        self.assertEqual([int(r[21:28][::-1], 2) for r in rows[:88:11]], [42, 79]*4)
        self.assertEqual(list(matches(rows)), [])
        self.assertEqual(replay(INITIAL, 24, "python").break_at, 153)

    def test_shift(self):
        _, rows = sample(install(SETTLE), [(t, 0, 28) for t in range(350)], "python")
        for offset in range(29):
            self.assertEqual([t+offset for t in matches(rows[offset:])],
                             [t for t in range(99, 350, 22) if t >= offset+99])
        self.assertEqual(list(matches(rows[:99])), [])
        self.assertEqual(list(matches(rows[:100])), [99])

    def test_reference(self):
        self.assertEqual(replay(SEED).first_mark, 110)
        run = replay(LATE, 150)
        self.assertIsNone(run.first_mark)
        self.assertEqual(run.break_at, 1385)
        with self.assertRaises(ValueError):
            replay(SEED, 9)
