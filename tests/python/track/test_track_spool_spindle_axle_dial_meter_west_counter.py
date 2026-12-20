"""All starting counts, both generated signs and every raw table output."""

from pathlib import Path
from io import StringIO
from contextlib import redirect_stdout
from unittest import TestCase, main, skipUnless

from research import REPO_ROOT
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.track.spool import spindle_axle_dial_meter_west_counter as counter
from research.track.spool import spindle_axle_dial_meter_west_rom as rom


class Certificate(TestCase):
    def test_addresses(self):
        sites = {rom.address(i) for i in range(256)}
        self.assertEqual(len(sites), 256)
        self.assertGreaterEqual(min(sites), 527)
        self.assertEqual(max(sites), 2155)
        cert = StringIO()
        with redirect_stdout(cert):
            rom.lean()
        lean = Path(REPO_ROOT, "Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestPanel.lean")
        self.assertIn(cert.getvalue(), lean.read_text())


@skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Signed(TestCase):
    def test_every_assignment(self):
        seen = set()
        for initial in range(4):
            for bit in (0, 1):
                x = counter.layout(f"00{bit}00", "1", initial, crop=8)
                seen.add((x.source, x.time, x.row.start))
                for flip in (False, True):
                    z = counter.observe(x, flip=flip)
                    self.assertEqual(z.source, bit)
                    self.assertEqual(z.sign, bit ^ flip)
                    delta = 1 if z.sign else -1
                    self.assertEqual(z.counts, tuple((initial+delta*k) % 4 for k in range(9)))
                    for value, panel in zip(z.counts, z.panels, strict=True):
                        expected = "".join(str(table >> (4*z.sign+value) & 1)
                                           for table in range(256))
                        self.assertEqual(panel, expected)
        self.assertEqual(len(seen), 1)


if __name__ == "__main__":
    main()
