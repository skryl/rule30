"""Three-bit controller, both branches and isolated diagnostic edits."""

from pathlib import Path
from unittest import TestCase, main, skipUnless

from research import REPO_ROOT
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.track.spool import spindle_axle_dial_meter_west_three as three
from research.transit.west.transit_west import inverse


class Certificate(TestCase):
    def test_commands(self):
        base = "Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatWestThree"
        for label, script in enumerate(three.PRESETS):
            other = (label >> 2) ^ int(label % 4 == 1)
            name = base + ("Preset" if other else "Feed") + ".lean"
            self.assertIn('"' + script + '"', Path(REPO_ROOT, name).read_text())
            self.assertEqual(len(three.OPENING + script), 1218)

    def test_byte_inverse(self):
        for width in (7, 8, 9, 11, 72, 133, 387):
            for commands in ("", "2", "02", "320021012"):
                row = bytearray(map(int, three.wall(1-width, width)))
                for d in reversed(commands):
                    row = inverse(row, int(d) & 1, int(d) >> 1)
                self.assertEqual(three.tape(commands, width), "".join(map(str, row)))


@skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Circuit(TestCase):
    def test_all_modes_and_mark_edit(self):
        seen = set()
        for initial in range(8):
            for bit in (0, 1):
                x = three.layout(f"00{bit}00", "1", initial, crop=8)
                seen.add((x.source, x.time, x.row.start, len(x.row.data), x.row.left))
                for edit in (None, "source"):
                    t = three.observe(x, flip=edit)
                    b = bit ^ (edit == "source")
                    self.assertEqual((t.mark, t.pin), (bit, 1-b))
                    self.assertEqual(t.signs, (b,)*9)
                    for k, ((q, sel, r, a), value) in enumerate(zip(t.commands, t.values, strict=True)):
                        pair = (initial + (1 if b else 3)*k) % 4
                        self.assertEqual((sel, q, r if b else a), (b, pair & 1, pair >> 1))
                        expected = pair + 4*(pair in (0, 3)) if b else (initial+3*k) % 8
                        self.assertEqual(value, expected)
        self.assertEqual(len(seen), 1)

    def test_late_changes(self):
        for bit in (0, 1):
            x = three.layout(f"00{bit}00", "1", 2, crop=10)
            original = three.observe(x)
            selector = three.observe(x, flip="selector")
            self.assertEqual(selector.signs, (1-bit,)*9)
            self.assertEqual(tuple(v & 1 for v in original.values),
                             tuple(v & 1 for v in selector.values))
            stored = three.observe(x, flip="stored")
            self.assertEqual(stored.values[0], original.values[0])  # sample then edit
            self.assertEqual(stored.values[1:], tuple(v ^ (4 if not bit else 0)
                                                       for v in original.values[1:]))
            if not bit:
                changed = three.observe(x, flip="carry")
                self.assertEqual((original.values[0] >> 1) & 1, 1)
                self.assertEqual((changed.values[0] >> 1) & 1, 0)
                self.assertEqual((original.values[0] ^ original.values[1]) >> 2, 1)
                self.assertEqual((changed.values[0] ^ changed.values[1]) >> 2, 0)

    def test_complete_exteriors(self):
        x = three.layout("00100", "1", 6)
        y = three.layout("00100", "1", 6, crop=8)
        self.assertEqual(x.row.start, -36*(x.time+1218)-2*x.time)
        self.assertEqual(x.row.left, three.wall(x.row.start-36, 36)[::-1])
        self.assertTrue(x.row.data.endswith(y.row.data))
        self.assertEqual(three.observe(x), three.observe(y))


if __name__ == "__main__":
    main()
