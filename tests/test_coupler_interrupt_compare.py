import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.coupler.interrupt.coupler_interrupt_compare import emit_back, emit_flight, replay


class TestComparison(unittest.TestCase):
    def test_tables(self):
        table = (Path(__file__).resolve().parents[1] / "Rule30" /
                 "CouplerInterruptCompareTable.lean").read_text()
        for generator in (emit_back, emit_flight):
            output = io.StringIO()
            with redirect_stdout(output):
                generator()
            self.assertIn(output.getvalue().strip(), table)

    def test_comparison(self):
        for backend in ("python", "auto"):
            for signal in (0, 1):
                for control in (0, 1):
                    _, data, alarm = replay(3-signal, 0, 0, control, backend)
                    self.assertEqual(data, signal)
                    self.assertEqual(alarm, 401 if signal == control else None)

    def test_repeated_repair(self):
        for n, k in ((3, 1), (4, 1), (5, 3), (10, 7)):
            for east in (0, 1, 0xDB39CA0005748FEB):
                for control in (0, 1):
                    _, data, alarm = replay(n, k, east, control)
                    self.assertEqual(alarm, 403*k+401 if data == control else None)

    def test_short_reference(self):
        with self.assertRaises(ValueError):
            replay(4, 3, 0, 1)
