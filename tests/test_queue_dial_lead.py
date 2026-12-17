from itertools import product
from pathlib import Path
import unittest

from research.queue_dial.lead.queue_dial_lead import HEADER, compile_row, panel, replay


class Lead(unittest.TestCase):
    def test_panel(self):
        shield, chart = panel()
        self.assertEqual(shield, {176, 432})
        self.assertEqual(chart[-1], [320])
        self.assertEqual(sum(map(len, chart)), 92)
        text = (Path(__file__).resolve().parents[1] / "Rule30/QueueDialLeadStrip.lean").read_text()
        self.assertIn(",\n".join(f"  {w}" for w in chart), text)

    def test_all_pairs(self):
        for n in range(3):
            words = ["".join(w) for w in product("01", repeat=n)]
            for a, b in product(words, repeat=2):
                due = 721+2321*n
                natural, edited = replay(a, b, "10"+b)[1]
                self.assertEqual(natural, due if a == b else None)
                self.assertEqual(edited, None if a == b else due)

    def test_literal_suffix(self):
        row, t, j, due = compile_row("01", "10", "11001", cycles=1)
        self.assertEqual(row.data[j+58+1-143-row.start:], HEADER+"11001")
        self.assertEqual((t, due), (209, 87302))
