from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.watch_head_canal.triple.watch_head_canal_triple import (
    INPUTS, command_window, install, replay, separation, verify_taps,
)


class Triple(TestCase):
    def test_taps(self):
        original = int(install(0, "000").data[::-1], 2)
        for w in INPUTS:
            verify_taps(w)
            a, b, c = map(int, w)
            self.assertEqual(original ^ int(install(0, w).data[::-1], 2),
                             a << 61 | b << 52 | c << 47)

    def test_windows(self):
        for length in (1, 2, 3, 8, 64):
            deadline = 180+129*separation(length)
            for w in INPUTS:
                interval = command_window(length, w)
                if "1" in w[::2]:
                    self.assertLess(interval[0], deadline)
                    self.assertGreater(interval[1], deadline)
                else:
                    self.assertIsNone(interval)

    def test_local_dispatch(self):
        for w in INPUTS:
            _, values = sample(install(0, w), [(t, 0, 2) for t in range(183)], "python")
            first = next((i for i, value in enumerate(values) if value == "01"), None)
            self.assertEqual(first, 180 if "1" in w[::2] else None)

    @skipUnless(EXE.is_file(), "native long replay")
    def test_ordinary(self):
        for w in INPUTS:
            self.assertEqual(replay(w)[1].first, 67260 if "1" in w[::2] else None)

    @skipUnless(EXE.is_file(), "native long replay")
    def test_interventions(self):
        for w in ("010", "011"):
            for t in (8, 75, 65888):
                result = replay(w, t)[1]
                self.assertEqual(result.first, 67260 if (t == 8) ^ (w[2] == "1") else None)
                if t != 75:
                    self.assertEqual(result.original, 1-int(w[2]))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            replay("101", 8)
        with self.assertRaises(ValueError):
            install(0, "1111")
        with self.assertRaises(ValueError):
            command_window(0, "010")
