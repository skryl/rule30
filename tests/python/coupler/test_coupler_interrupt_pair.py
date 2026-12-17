import io
import unittest
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path

from research.canal.climb_relay.canal_climb_relay import prepare
from research.coupler.interrupt_pair.coupler_interrupt_pair import emit, replay
from research.forward_loom_braid.relay.forward_loom_braid_relay import TABLE
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


class TestInterruptCommand(unittest.TestCase):
    def test_certificate(self):
        root = Path(__file__).resolve().parents[3] / "Rule30"
        out = io.StringIO()
        with redirect_stdout(out):
            emit()
        self.assertIn(out.getvalue().strip(),
                      (root / "CouplerInterruptPairTable.lean").read_text())

    def test_command(self):
        for bits, expected in (("00", 336), ("01", None), ("10", None), ("11", 323)):
            self.assertEqual(replay(2, 0, bits, "python")[1], expected)
            for n in (2, 3, 6):
                for east in (0, 1, 0x1896739A8016C6F36A3243A7):
                    self.assertEqual(replay(n, east, bits)[1], expected)

    def test_gated_relay(self):
        panel = prepare(["nor"] + ["keep"]*11, "0"*11)
        example = panel.seed(0, 0)
        for bits, old, pin in product(("00", "01", "10", "11"), range(2), range(2)):
            src = panel.seed(old, pin)
            row = Row(src.data[:104]+bits+src.data[106:], 1, src.left, src.right)
            for i, (v, w) in enumerate(zip(row.data, example.data), 1):
                if v != w:
                    self.assertIn(i, (105, 106, panel.start, panel.start+13))
            samples, expected = [], []
            value = old
            for j, (mode, b) in enumerate(zip(panel.modes, str(pin)+panel.fresh)):
                samples.append((29*j+17, panel.start-16*j+2, 1))
                value = TABLE[mode] >> (2*value+int(b)) & 1
                expected.append(str(value))
            self.assertEqual(sample(row, samples)[1], expected)
            date = {"00": 337, "01": 403*panel.n+311 if value else None,
                    "10": None, "11": 324}[bits]
            for site, word, delay in ((0, "000", 0), (-7, "00", 13)):
                _, tick = first(row, word, 403*panel.n+360, "auto", site=site, vertical=True)
                self.assertEqual(tick, None if date is None else date+delay)
