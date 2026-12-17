from unittest import TestCase

from research.compass_queue.flare_column.compass_queue_flare_column_focus import replay
from research.general.rule30.rule30 import Program


class Focus(TestCase):
    def test_first_generated(self):
        for bit, tick in [("1", 20796), ("0", 14108)]:
            for edit in (False, True):
                y = replay(Program((bit, "")), "1", "", flip=edit)
                self.assertEqual(y.first, tick if (bit == "1") != edit else None)

    def test_original_and_empty(self):
        q = Program(("1", ""))
        self.assertEqual(replay(q, "0", "1", backend="python").first, 1568)
        self.assertIsNone(replay(q, "0", "0").first)
        self.assertIsNone(replay(q, "", "").first)
        self.assertEqual(replay(q, "", "1").first, 314)
