import unittest

from research.general.grid_revisit import grid_revisit_visit_quad_beat as beat
from research.general.orbits.orbits import EXE


class BeatTest(unittest.TestCase):
    def test_load_and_limits(self):
        for i in range(20):
            row = beat.install(i)
            self.assertEqual(len(row.data), 16+56*beat.copies(i)+73)
            self.assertEqual(row.start, 1-len(row.data))
            self.assertIn(beat.skip(i), range(3))
        for bad in ({"count": -1}, {"count": 1, "at": 2}, {"edit": "missing"}):
            with self.assertRaises(ValueError):
                beat.replay(**bad)

    def test_all_phases(self):
        for i in range(8, 17):
            engine, found = beat.replay(i)
            if EXE.is_file():
                self.assertNotEqual(engine, "python")
            self.assertEqual(len(found), i+1)
            for j, v in enumerate(found):
                self.assertEqual(v.tick, 12*beat.skip(i)+96*j+13)
                self.assertEqual((v.marker, v.flag), (int(i == j),)*2)
                self.assertEqual((v.low, v.middle), (j & 1, (j >> 1) & 1))
                self.assertEqual(v.register, (j % 8) ^ (2*(i == j)*(j & 1)))
                self.assertEqual(v.output, int(i != j) if j % 8 == 0 else None)

    def test_two_separate_edits(self):
        for i in (0, 9, 16):
            _, baseline = beat.replay(i)
            for j in {0, i, min(i, 7), min(i, 8)}:
                for edit in ("flag", "low"):
                    _, found = beat.replay(i, edit=edit, at=j)
                    self.assertEqual(found[:-1], baseline[:j])
                    v = found[-1]
                    self.assertEqual(v.flag, int(i == j))
                    a = v.low ^ (edit == "low")
                    h = v.flag ^ (edit == "flag")
                    self.assertEqual(v.register, (j & 4) | ((v.middle ^ (h & a)) << 1) | a)
                    if j % 8 == 0:
                        self.assertEqual(v.output, 1-baseline[j].output)
                        self.assertEqual(v.suffix, baseline[j].suffix)

    def test_short_python_replay(self):
        for edit in (None, "low", "flag"):
            result = beat.replay(1, edit=edit, backend="python")
            self.assertEqual(result[0], "python")
            self.assertEqual(result[1], beat.replay(1, edit=edit)[1])


if __name__ == "__main__":
    unittest.main()
