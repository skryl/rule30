import unittest

from research.drum.pitch_port.drum_pitch_port import DEMO, HEAD, install, replay


class DrumPitchPortTests(unittest.TestCase):
    def test_all_opcodes(self):
        self.assertEqual(len(set(DEMO)), 8)
        for start in (0, 1):
            _, count, bits, trials = replay(1, start, DEMO)
            self.assertEqual(count, 160)
            self.assertEqual(bits, [start, start, 1-start, 1, 0, 1, 0, 1, 0])
            self.assertEqual(trials, 40)

    def test_preparation(self):
        a = install(1, 0, ("100", "111"))
        b = install(1, 1, ("100", "111"))
        self.assertEqual([i for i in range(a.start, 8) if a[i] != b[i]], [-1])
        for u in (0, 1):
            for v in (0, 1):
                self.assertEqual(HEAD[u][v], HEAD[0][0] + (u << 15) + (v << 18))

    def test_backend_and_tails(self):
        program = ("000", "111", "110")
        raw = replay(1, 1, program)
        scalar = replay(1, 1, program, "python", "101", "1101")
        self.assertEqual(raw[1:], scalar[1:])

    def test_bad_inputs(self):
        for args in ((0, 0, DEMO), (1, 2, DEMO), (1, 0, ()), (1, 1, ("00",)), (1, 0, ("012",))):
            with self.assertRaises(ValueError):
                install(*args)
