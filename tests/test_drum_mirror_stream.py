import unittest

from research.drum.mirror_stream.drum_mirror_stream import install, replay


class DrumMirrorStreamTests(unittest.TestCase):
    def test_eight_successive_groups(self):
        plan = [(f"{k:03b}"[::-1], k % 3) for k in range(8)]
        expected = "".join(word for word, _ in plan)
        for autonomous in (False, True):
            _, sent, seen, tick, edits = replay(plan, autonomous)
            self.assertEqual((sent, seen), (expected, expected))
            self.assertEqual(tick, 8736)
            self.assertEqual(not edits, autonomous)

    def test_common_controlled_layout(self):
        a = [("001", 0), ("010", 1)]
        b = [("011", 0), ("110", 1)]
        self.assertEqual(install(a, False), install(b, False))
        self.assertNotEqual(install(a), install(b))

    def test_nonblank_tails(self):
        plan = [("010", 0), ("100", 0)]
        for mode in (False, True):
            expected = replay(plan, mode)
            scalar = replay(plan, mode, "python", "10001", "110")
            self.assertEqual(expected[1:], scalar[1:])

    def test_empty_and_errors(self):
        self.assertEqual(replay([])[1:], ("", "", 0, []))
        with self.assertRaises(ValueError):
            replay([("000", -1)])
        with self.assertRaises(ValueError):
            replay([("1111", 0)])
