from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.watch_head_canal.overview.watch_head_canal import WALL
from research.watch_head_canal.fork_full.watch_head_canal_fork_full import (
    CASES, INVERSE, T, WIDTH, alarm_time, install, replay, target, timing, west,
)


class ForkPatch(TestCase):
    def test_geometry(self):
        self.assertEqual([alarm_time(w) for w in ("00", "01", "11", "10")],
                         [None, 1036049, 1036192, 1063869])
        for w in ("01", "11", "10"):
            self.assertEqual(alarm_time(w, n=125)-alarm_time(w), 125*129)
        self.assertEqual(alarm_time("11", "bypass"), alarm_time("11"))
        self.assertIsNone(alarm_time("10", "child"))
        for size in (15, 16, 547, 548, 549):
            self.assertEqual(len(target(size)), size)
            self.assertEqual(target(size)[:-15][::-1], (WALL*2)[:size-15])
        with self.assertRaises(ValueError):
            timing("00", "bypass")
        with self.assertRaises(ValueError):
            install("01", -1)
        with self.assertRaises(ValueError):
            target(14)

    @skipUnless(INVERSE.is_file() and EXE.is_file(), "run make preload_fast orbit_fast")
    def test_common_patch(self):
        _, row = install("10")
        self.assertEqual((row.start, len(row.data)), (44650, 284175))
        self.assertEqual(row.data[WIDTH-641:WIDTH], west("scalar", 641)[1])
        self.assertEqual(sample(row, [(T, row.start+T, WIDTH)])[1], [target()])
        for tape in ("00", "01", "11"):
            _, trial = install(tape)
            self.assertEqual(trial.data[:WIDTH], row.data[:WIDTH])
            self.assertEqual(trial.left, row.left)
            self.assertEqual(trial.right, row.right)
            self.assertEqual([i for i, (a, b) in enumerate(zip(row.data[WIDTH:],
                                                               trial.data[WIDTH:])) if a != b],
                             {"00": [22], "01": [17, 22], "11": [17]}[tape])

    @skipUnless(INVERSE.is_file() and EXE.is_file(), "run make preload_fast orbit_fast")
    def test_all_local_states(self):
        for (tape, edit), (_, _, _, state) in CASES.items():
            with self.subTest(tape=tape, edit=edit):
                _, _, _, taps, result, when = replay(tape, edit, n=3)
                if edit is None:
                    self.assertEqual(taps, {"00": "000100", "01": "011011",
                                            "11": "101011", "10": "110111"}[tape])
                self.assertEqual(result, state)
                self.assertEqual(when, alarm_time(tape, edit, 3))
