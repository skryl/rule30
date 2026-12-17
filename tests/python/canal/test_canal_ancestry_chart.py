from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import unittest

from research.canal.ancestry_eight.canal_ancestry_chart import incoming, install, lean, trial, warnings


class TestAncestryChart(unittest.TestCase):
    def test_table(self):
        source = Path(__file__).resolve().parents[3] / "Rule30" / "CanalAncestryEightTable.lean"
        output = StringIO()
        with redirect_stdout(output):
            lean()
        self.assertEqual(output.getvalue(), source.read_text())

    def test_cones(self):
        for word in range(512):
            row = install(3, word, 9)
            window = list(row.cone(1, 1, 8))[-1]
            self.assertEqual(incoming(word), int(window[0]))

    def test_short_and_edited(self):
        for backend in ("auto", "python"):
            self.assertEqual(trial(0x10e76cf6de, 31, backend)[1:], ("0", "0"))
            self.assertEqual(trial(0xf5826774, 32, backend)[1:], ("1", "1"))
            self.assertEqual(trial(0x23be7bcc, 32, backend)[1:], ("1", "0"))

    def test_all_ticks(self):
        for n in (1, 2, 3, 4, 13):
            for tail in ("0", "10001", "11"):
                row = install(11, 0xadb, 16, 41*n, tail)
                self.assertEqual(warnings(row, 129*n), (129*n-8, 129*n))
        # Coupler with a high contact permanently silences the station.
        row = install(4, 0x5810d0c7, 31, 41)
        self.assertEqual(warnings(row, 2000), (None, None))
