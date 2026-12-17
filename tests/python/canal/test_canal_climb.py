from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import unittest

from research.canal.climb.canal_climb import cycle, lean, medium, mount, replay


class TestCanalClimb(unittest.TestCase):
    def test_chart(self):
        source = Path(__file__).resolve().parents[3] / "Rule30" / "CanalClimbTable.lean"
        output = StringIO()
        with redirect_stdout(output):
            lean()
        self.assertEqual(output.getvalue(), source.read_text())

    def test_every_link(self):
        for n, east in [(0, 0), (1, 0x175), (3, 0), (5, 0x53a88efa5)]:
            dates = [16*j+k for j in range(n) for k in (3, 8, 15)]
            for backend in ("auto", "python"):
                self.assertEqual(replay(n, east, backend)[1:], (107*n+93, dates))

    def test_mismatch(self):
        for (phase, width, word), _, _ in cycle():
            self.assertGreaterEqual(width, 41)
            self.assertNotEqual(word % (1 << 41), medium(41, phase))

    def test_blank(self):
        row = mount(10, 0)
        self.assertFalse(any(row[i] for i in range(1190, 1231)))
