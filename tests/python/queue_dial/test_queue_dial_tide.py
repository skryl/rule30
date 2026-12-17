from pathlib import Path
import unittest

from research.queue_dial.tide.queue_dial_tide import appointments, path, replay, slots


class Tide(unittest.TestCase):
    def test_table(self):
        shapes = path()
        table = slots()
        self.assertEqual(len(shapes), 118)
        self.assertEqual(sum(len(w) for _, w in shapes), 226)
        self.assertEqual(shapes[52], (19, [408896]))
        self.assertEqual(len(table), 78)
        source = Path(__file__).resolve().parents[3] / "Rule30/QueueDialTideTable.lean"
        text = source.read_text()
        self.assertIn(",\n".join(f"  ⟨{n},{w}⟩" for n, w in shapes), text)
        self.assertIn("def slots : List Nat := "+str(table), text)

    def test_delay(self):
        table = slots()
        for m in range(337, 337+78*143):
            (s, x), (t, y) = appointments(m, table)
            self.assertEqual(x-s, -m)
            self.assertEqual(y-t, -m)
            self.assertLessEqual(3*s+40, 2*m)
            self.assertLessEqual(t+22, m)

    def test_crossing(self):
        for i, j, end in ((0, 0, 11061), (0, 1, None), (1, 0, None), (1, 1, 17925)):
            self.assertEqual(replay(i, j, (0, 33, 44, 77))[1:], (end, 4))
