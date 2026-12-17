from unittest import TestCase

from research.general.rule30.rule30 import words
from research.watch_head_canal.dock_seed.watch_head_canal_dock_seed import commands, placement, replay


class DockSeed(TestCase):
    def test_layout(self):
        expected = {"": (2, -64), "0": (10, -64), "1": (14, 32),
                    "00": (74, 0), "01": (106, 32), "10": (78, 768), "11": (110, 800)}
        for w in words(2):
            self.assertEqual(placement(w), expected[w])

    def test_replay(self):
        expected = {"": None, "0": None, "1": 98,
                    "00": None, "01": 6, "10": 7090, "11": 770}
        for w in words(2):
            self.assertEqual(replay(w)[0], expected[w])

    def test_generated(self):
        trace = list(commands("10"))
        self.assertEqual([v.tape for v in trace], ["10", "01", "1", "1"])
        self.assertEqual([v.tick for v in trace], [0, 770, 818, 7090])
        self.assertEqual([v.tap for v in trace], [1, 4, 7, 10])
        self.assertEqual([v.position for v in trace], [-765, 0, 32, 0])
        self.assertEqual([v.value for v in trace], [0, 1, 0, 0])

    def test_edits(self):
        for edit, last in (((0, -765), 8351), ((818, 32), 3567)):
            self.assertEqual(replay("10", edit), (None, f"{last:015b}"[::-1]))
        self.assertEqual(replay("10", (769, -1))[0], 770)

    def test_extensions(self):
        self.assertEqual(replay("001")[0], 6326)
        self.assertEqual(replay("001", (54, 32)), (None, f"{3567:015b}"[::-1]))
        self.assertEqual(replay("000")[0], 1022)
        self.assertEqual([c.tick for c in commands("001")], [0, 6, 54, 6326])

    def test_limits(self):
        with self.assertRaises(ValueError):
            replay("100")
        with self.assertRaises(ValueError):
            placement("2")
