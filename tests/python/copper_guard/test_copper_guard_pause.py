from unittest import TestCase

from research.compass.tally.compass_tally import evolve
from research.copper_guard.pause.copper_guard_pause import canonical, compare_holds, previous, replay
from research.general.rule30.rule30 import Program


class GuardPause(TestCase):
    def test_previous_and_period(self):
        for width in range(9):
            for word in range(1 << width):
                self.assertEqual(previous(evolve(word, 1), width), word)
                self.assertEqual(evolve(word, 1 << width), word)

    def test_blank_crossing(self):
        for tape in ("", "0", "1"):
            q = replay(Program(("",)), tape)
            self.assertGreater(q.samples, q.first_ink)
            self.assertGreaterEqual(q.first_ink, q.age + 5)
            self.assertGreater(q.block_bits, q.frame_width)

    def test_offsets(self):
        for radius, extra in ((0, 0), (4, 7)):
            q = replay(Program(("",)), "", radius=radius, extra=extra, backend="python")
            self.assertEqual(q.backend, "python")
            self.assertEqual(q.age, 32)

    def test_tables(self):
        self.assertEqual(canonical(2, 32), 8)
        for age in (0, 1, 4, 28, 32, 224, 448):
            self.assertEqual(compare_holds(2, age), 128)
