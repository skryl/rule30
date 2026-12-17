import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.canal.climb.canal_climb import mount
from research.coupler.interrupt.coupler_interrupt_parity import emit, replay


class TestInterruptParity(unittest.TestCase):
    def test_certificate(self):
        root = Path(__file__).resolve().parents[3] / "Rule30"
        out = io.StringIO()
        with redirect_stdout(out):
            emit()
        self.assertIn(out.getvalue().strip(),
                      (root / "CouplerInterruptParityTable.lean").read_text())

    def test_uninterrupted(self):
        for n in (4, 5, 8, 16, 64):
            for east in (0, 1, 0xADFA577DD438B00444561):
                _, bits = replay(n, east)
                self.assertEqual(len(bits), n-1)
                for i, value in enumerate(bits[:-1]):
                    self.assertEqual(int(value), int(bits[0]) ^ (i % 2))

    def test_three(self):
        tail = 0x1896739A8016C6F36A3243A7
        root = Path(__file__).resolve().parents[3] / "Rule30"
        data = hex(int(mount(3, tail).data[::-1], 2))
        self.assertIn(data, (root / "CouplerInterruptEdge.lean").read_text())
        for backend in ("python", "auto"):
            self.assertEqual(replay(3, tail, backend)[1], "00")
            self.assertEqual(replay(4, tail, backend)[1], "101")
