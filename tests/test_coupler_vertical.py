import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.copper.equal.copper_equal import contact
from research.copper.loop.copper_loop import prior, placement
from research.coupler.vertical.coupler_vertical import emit, sequence, replay, monitor
from research.general.orbits.orbits import sample
from research.queue_veto.generated.queue_veto_generated import ANCHOR, plate, wall
from research.general.rule30.rule30 import Row

MARKER = f"{0xC1FBF13C39482254520A905482A41:0116b}"[::-1]


class TestStationaryWord(unittest.TestCase):
    def test_certificate(self):
        root = Path(__file__).resolve().parents[1] / "Rule30"
        out = io.StringIO()
        with redirect_stdout(out):
            emit()
        self.assertIn(out.getvalue().strip(), (root / "CouplerVerticalTable.lean").read_text())
        self.assertEqual(sequence()[19:], MARKER)
        self.assertEqual(MARKER[39:53], "10000010010100")
        self.assertEqual(MARKER[-2:], "11")

    def test_monitor(self):
        self.assertEqual(monitor(MARKER), 115)
        self.assertEqual(monitor("01"*257 + MARKER), 629)
        for i, digit in enumerate(MARKER):
            altered = MARKER[:i]+str(1-int(digit))+MARKER[i+1:]
            self.assertIsNone(monitor(altered))

    def test_generated(self):
        for k in (3, 6, 9):
            for bit in (0, 1):
                _, row = plate(k, bit)
                self.assertEqual(replay(row, 238)[1], None if bit else 206)
                if not bit:
                    self.assertIsNone(replay(row, 238, flip=(0, 31))[1])

    def test_packet(self):
        for backend in ("auto", "python"):
            for suffix in ("", "1", "1110001"*34):
                packet = Row(f"{0xADB:016b}"[::-1]+suffix, 1, wall(11))
                _, bits = sample(packet, [(i, -30, 1) for i in range(135)], backend)
                self.assertEqual("".join(bits), sequence())

    def test_approach(self):
        # Illustrative sections of the anchor for all 42 possible shifts.
        _, strips = sample(ANCHOR, [(i, -31, 42) for i in range(6, 512)])
        for column in zip(*strips):
            self.assertNotIn(MARKER[39:53], "".join(column))

    def test_terminal_cones(self):
        for direct, tail in [placement(k)[2:] for k in range(8)] + [(False, "0"*79)]:
            for build, veto in ((prior, (1, 31)), (contact, (0, 30))):
                for backend in ("auto", "python"):
                    for bit in (0, 1):
                        row = build(bit, direct, tail)
                        _, time = replay(row, 238, backend)
                        self.assertEqual(time, None if bit else 207)
                    row = build(0, direct, tail)
                    _, time = replay(row, 238, backend, flip=veto)
                    self.assertIsNone(time)
