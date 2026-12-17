import unittest

from research.bobbin.orbit.bobbin_orbit import (
    EXE, INVERSE_EXE, H, P, X, Y, Z, decode, flush, replay, sweep,
)


class SourceTests(unittest.TestCase):
    def test_flush_all_stages(self):
        for count in (0, 1, 2, 3, 7, 64, 257):
            stages = flush(count)
            self.assertEqual(stages[0], Y*count+H)
            self.assertEqual(stages[-1], "")
            self.assertEqual(sum(map(len, stages)), 26*(count+1)+2)
            phase = 4
            for before, after in zip(stages, stages[1:]):
                actual, phase = sweep(before, phase)
                self.assertEqual(actual, after)

    def test_repeated_turns(self):
        current = X
        for k in range(301):
            self.assertEqual(current, Y*(k//3)+(X, P, Z)[k % 3])
            current, phase = sweep(current)
            self.assertEqual(phase, 4)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(0)
        with self.assertRaises(ValueError):
            replay(4, stop=2)
        with self.assertRaises(ValueError):
            decode("1")
        with self.assertRaises(ValueError):
            flush(-1)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class PhysicalTests(unittest.TestCase):
    def test_raw_and_current_row(self):
        trial = replay()
        self.assertEqual(trial.glyphs, (X, P, Z, X))
        self.assertEqual(trial.last.tickets, ("01110", "10010", Y))
        self.assertEqual(trial.last.fifo, Y+X)
        self.assertEqual(trial.alarms, ())

    def test_initial_and_diagnostic(self):
        initial = replay(3, stop=0)
        self.assertEqual(initial.glyphs, (H, P, "00000"))
        self.assertEqual(initial.alarms, (76027,))
        later = replay(6, stop=3)
        self.assertEqual(later.glyphs, (X, P, Z, H, P, "00000"))
        self.assertEqual(later.last.fifo, Y+H)
        self.assertEqual(later.alarms, (284638,))


if __name__ == "__main__":
    unittest.main()
