import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.coupler.interrupt.coupler_interrupt import ancestors, emit, emit_flight, replay


class TestInterrupt(unittest.TestCase):
    def test_support(self):
        width, words = list(ancestors())[-1]
        self.assertEqual(width, 121)
        self.assertEqual(sorted(v >> 93 for v in words),
                         [0x1FD69C1, 0x39072C1, 0x84BB2C1, 0xEFD69C1])

    def test_tables(self):
        root = Path(__file__).resolve().parents[3] / "Rule30"
        for generator, module in ((emit, "Back"), (emit_flight, "Flight")):
            out = io.StringIO()
            with redirect_stdout(out):
                generator()
            self.assertIn(out.getvalue().strip(),
                          (root / f"CouplerInterrupt{module}.lean").read_text())

    def test_early_cycle(self):
        for n in (1, 2, 4, 7):
            for k in sorted({0, n//2, n-1}):
                for east in (0, 0xABE657435FDABB713123):
                    self.assertEqual(replay(n, k, east, 106)[1], 336+403*k)
                    self.assertIsNone(replay(n, k, east, 95)[1])

    def test_scalar(self):
        for k in (0, 1):
            self.assertEqual(replay(2, k, 0xA7F3BD1504531, 106, "python")[1], 336+403*k)
            self.assertIsNone(replay(2, k, 0xA7F3BD1504531, 95, "python")[1])
