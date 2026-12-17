import unittest

from research.compass_bell.seven_well import compass_bell_aperture_seven_well as well
from research.compass_bell.seven_spring.compass_bell_aperture_seven_spring import replay


class GeneratedHeads(unittest.TestCase):
    def test_setup(self):
        self.assertEqual(well.PHASES, 260000)
        for b, size in enumerate((214240000, 206960000)):
            self.assertEqual(sum(map(well.width, well.tokens(well.start(b)))), size)
            self.assertEqual(well.appendant("X", b), (1684+15*b,))

    def test_literal_scans(self):
        frame = well.start(0)
        self.assertEqual(well.direct(frame, "X"), well.advance(frame, "X", timed=True))
        for _ in range(27):
            frame = well.advance(frame, "X")[0]
        # The minimum sufficient clock fits in a direct token replay.
        frame = frame._replace(k=8)
        for e in (False, True):
            self.assertEqual(well.direct(frame, "X", e), well.advance(frame, "X", e, True))
        for t in (279, 559):
            frame = well.Frame(7, t, (2, 3)+well.start(0).data[2:82]+(0, 0))
            self.assertEqual(well.direct(frame, "X"), well.advance(frame, "X", timed=True))

    def test_raw_positions(self):
        expected = (4911290438622212536887580000, 4911290435245071197991840001)
        for b in (0, 1):
            for e in (0, 1):
                pulse, = well.replay(str(e), b=b, timed=True)
                self.assertEqual(pulse.index, expected[b])
                self.assertEqual(pulse.index % well.PHASES, b)
                self.assertEqual(pulse.next_appended_digit, 2+(b ^ e))

    def test_same_edited_suffix(self):
        for g in well.TABLE:
            for b in (0, 1):
                for edits in ("0000", "0110"):
                    pulses = well.replay(edits, g, b)
                    states = replay(edits, g, b)
                    self.assertEqual("".join(str(p.phase) for p in pulses), states[:-1])
                    for i, pulse in enumerate(pulses):
                        self.assertEqual(pulse.next_appended_digit, 2+(pulse.phase ^ int(edits[i])))


if __name__ == "__main__":
    unittest.main()
