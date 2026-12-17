import unittest

from research.compass_bell_seven_sound.clash.compass_bell_aperture_seven_sound_clash import patch, population, replay, source, west_width


class ClashTests(unittest.TestCase):
    def test_independent_width(self):
        r = 3
        left, right = {}, {}
        for m in range(r+1):
            for n in range(r+1):
                start, size, field = patch(m, n, padding=r)
                w = west_width(r)
                self.assertEqual(start, 1-w)
                self.assertEqual(size, w + 533*r + 98)
                a, b = field % (1 << w), field >> w
                self.assertEqual(left.setdefault(m, a), a)
                self.assertEqual(right.setdefault(n, b), b)
        self.assertEqual(len(set(left.values())), r+1)
        self.assertEqual(len(set(right.values())), r+1)

    def test_physical_clock(self):
        for m in range(4):
            for n in range(4):
                r = replay(m, n, limit=8000)
                expected = 246+1677*m if m < n else 259+1677*n if n < m else None
                self.assertEqual((r.alarm, r.missing), (expected, expected))
                self.assertEqual(r.pulses, tuple(range(12, r.through+1, 13)))
                for j, s in enumerate(r.pins):
                    self.assertEqual((s.time, s.west, s.east), (232+1677*j, j == m, j == n))
                    self.assertEqual(s.same, s.west == s.east)
                    self.assertEqual(s.mark, s.west ^ s.east)
                    self.assertEqual(s.repeat, s.mark)

    def test_ordinary_signed_words(self):
        for w in ("", "0", "1", "1001", "101001", "1110", "101"):
            a, b = population(w)
            row = replay(a, b)
            _, first, _ = source(w, 5)
            self.assertEqual(row.alarm is not None, first is not None)

    def test_every_pass(self):
        for m, n in ((2, 3), (3, 2), (2, 2), (0, 0), (0, 2)):
            w = "1"*(2**m)+"0"*(2**n)
            self.assertEqual(population(w, power=True), (m, n))
            raw = replay(m, n, limit=12000)
            sizes, first, command = source(w, len(raw.pins))
            self.assertEqual(len(raw.pins), len(sizes))
            for j, sample in enumerate(raw.pins):
                self.assertEqual(sample.mark, first == j)
                self.assertEqual(sample.west, w.count("1") >> j & 1)
                self.assertEqual(sample.east, w.count("0") >> j & 1)
                self.assertGreaterEqual(sizes[j], 3*(2**j)*len(w)+6)
            if first is not None:
                self.assertEqual(command, sum(sizes)-4)
                self.assertEqual(raw.alarm, raw.pins[-1].time+(27 if n < m else 14))
            else:
                self.assertIsNone(raw.alarm)

    def test_computed_gate(self):
        for m, n in ((2, 3), (3, 2), (2, 2)):
            for j in range(3):
                t = 235+1677*j
                old = replay(m, n, limit=t+24)
                new = replay(m, n, flip=(t, 7), limit=t+24)
                self.assertEqual(old.pins[-1].same ^ new.pins[-1].same, 1)
                self.assertEqual(old.alarm is not None, not old.pins[-1].same)
                self.assertEqual(new.alarm is not None, not new.pins[-1].same)
                if old.pins[-1].same:
                    self.assertEqual(new.alarm, t+24)

    def test_two_way_edits(self):
        for m, n in ((2, 3), (2, 2)):
            ordinary = replay(m, n, limit=7200)
            for delay, site in ((0, 8), (3, 7)):
                trial = replay(m, n, limit=7200, flip=(232+1677*m+delay, site))
                self.assertEqual(trial.pins[m].same ^ ordinary.pins[m].same, 1)
                self.assertNotEqual(trial.alarm is None, ordinary.alarm is None)
                if m == n:
                    self.assertEqual(trial.alarm, 232+1677*m+(14 if site == 8 else 27))

    def test_invalid(self):
        for word in ("", "1", "0111", "010101"):
            with self.assertRaises(ValueError):
                population(word, power=True)
        with self.assertRaises(ValueError):
            replay(2, 3, limit=459, flip=(472, 7))


if __name__ == "__main__":
    unittest.main()
