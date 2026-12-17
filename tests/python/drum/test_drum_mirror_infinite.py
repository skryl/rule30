import unittest

from research.drum.mirror_stream.drum_mirror_stream import install, replay, script, strip


class DrumMirrorInfiniteTests(unittest.TestCase):
    def test_later_commands_leave_existing_cells_fixed(self):
        words = (("010", 0), ("000", 1), ("101", 0))
        for mode in (False, True):
            commands = ()
            prev = ""
            for word, wait in words:
                commands += script(word, wait, mode)
                longer = strip(commands)
                self.assertTrue(longer.endswith(prev))
                prev = longer

    def test_unedited_background(self):
        baseline = [("100", 0)]*3
        requests = [("001", 0), ("111", 0), ("010", 0)]
        self.assertEqual(install(baseline), install(requests, False))
        self.assertEqual(replay(baseline, False)[-1], [])
        self.assertEqual(replay(requests, False)[2], "001111010")
