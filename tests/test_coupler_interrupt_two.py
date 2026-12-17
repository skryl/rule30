import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.canal.climb.canal_climb import mount
from research.coupler.interrupt.coupler_interrupt import replay
from research.coupler.interrupt.coupler_interrupt_two import emit, emit_rising, rising_words


class TestTwoCycles(unittest.TestCase):
    def test_tables(self):
        root = Path(__file__).resolve().parents[1] / "Rule30"
        for generator, module in ((emit, "TwoTable"), (emit_rising, "RiseTable")):
            out = io.StringIO()
            with redirect_stdout(out):
                generator()
            self.assertIn(out.getvalue().strip(),
                          (root / f"CouplerInterrupt{module}.lean").read_text())

    def test_two_possibilities(self):
        possible = rising_words()
        actual = {int(mount(2, v).data[:123][::-1], 2) for v in (0, 1)}
        self.assertEqual(actual, possible)
        self.assertEqual({w >> 93 for w in possible}, {0x239072C1, 0x384BB2C1})
        first, second = sorted(actual)
        self.assertEqual((first ^ second) & -(first ^ second), 1 << 107)
        for value in possible:
            self.assertEqual(value >> 104 & 3, 2)

    def test_interrupt(self):
        for n, k in ((2, 0), (3, 1), (4, 1), (8, 6), (12, 10)):
            for east in (0, 1, 0xFABC987270CC198D99):
                self.assertEqual(replay(n, k, east, 105)[1], 323 + 403*k)
                self.assertEqual(replay(n, k, east, 106)[1], 336 + 403*k)
        for bit, delay in ((105, 323), (106, 336)):
            self.assertEqual(replay(3, 1, 0x530CC, bit, "python")[1], delay+403)
