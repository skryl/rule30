import unittest

from research.flare.beam_dock.flare_beam_dock import prepare, run


class BeamDock(unittest.TestCase):
    def test_generated_commands(self):
        for engine in ("auto", "python"):
            for i, trace, end in ((2, "110", 1810), (3, "1101", 2866), (4, "11010", 8146)):
                r = run("1", ("10",), i, backend=engine)
                self.assertEqual(r.heads, trace)
                self.assertEqual(r.through, end)
                self.assertEqual(r.alarm, end if trace[-1] == "1" else None)
                self.assertEqual(r.changed_alarm, end if trace[-1] == "0" else None)

    def test_phase_shift(self):
        r = run("1", ("1",), 3, margin=143)
        self.assertEqual((r.tick, r.site, r.alarm), (43, 1555, 3152))
        self.assertIsNone(r.changed_alarm)

    def test_geometry(self):
        with self.assertRaises(ValueError):
            prepare(1, 1, 86)
        with self.assertRaises(ValueError):
            prepare(1, 11, 86)
        with self.assertRaises(ValueError):
            run("1", ("10",), 1)


if __name__ == "__main__":
    unittest.main()
