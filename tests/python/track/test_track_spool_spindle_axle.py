"""Actual high-byte intervention and stationary 0100 readout."""

import itertools
import unittest

from research.general.orbits.orbits import EXE, sample
from research.track.spool import spindle_axle as axle
from tests.python.track.test_track_spool_spindle_burst import source
from tests.python.track.test_track_spool_spindle_reel import successor


class Axle(unittest.TestCase):
    def test_unconstrained_east(self):
        width, ticks, station = axle.ADAPTER
        for b, east in itertools.product(range(2), range(1024)):
            state = ((256*east+(64 << b)) << width)+station
            for _ in range(ticks):
                state ^= (state >> 1) | (state >> 2)
            self.assertEqual(state % 65536, (0x9210, 0x8710)[b])

    def test_clock(self):
        trace = "".join(axle.clock(t) for t in range(120))
        self.assertEqual(trace[:60], trace[60:])
        self.assertNotIn("0100", trace)

    def test_assertions(self):
        for options in ({"margin": -1}, {"ordinal": 1}, {"pos": 1}, {"pos": -1}):
            with self.assertRaises(ValueError):
                axle.layout("11011", "101", **options)
        for word in ("1", "11", "111", "01s01", ""):
            with self.assertRaises(ValueError):
                axle.layout(word, "1")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the complete detector cone")
    def test_station(self):
        for b in range(2):
            word = f"00{b}00"
            payload = "101"
            expected = list(source(word, payload))
            expected.append(successor(*expected[-1]))
            for pos, edit in ((0, False), (0, True), (2, True)):
                _, trace = axle.replay(word, payload, edit=edit, pos=pos, beyond=1200)
                self.assertEqual(trace.before, str(b))
                self.assertEqual(trace.launch, 480)
                self.assertEqual(trace.cutoff, 29998)
                self.assertEqual(trace.epochs[:3], expected[:3])
                if edit:
                    other = list(source(f"00{1-b}00", payload))
                    self.assertEqual(trace.epochs[-1], successor(*other[-1]))
                if not edit:
                    self.assertEqual(trace.epochs, expected)
                active = bool(b) != edit
                self.assertEqual(trace.trit, 0x9D36 if active else 0x8710)
                self.assertEqual(trace.reports, active)
                if active:
                    self.assertEqual(trace.history[trace.cutoff-3:trace.cutoff+1], "0100")
                else:
                    self.assertEqual(trace.history[:trace.cutoff],
                                     "".join(axle.clock(t) for t in range(trace.cutoff)))
                    self.assertEqual(set(trace.history[trace.cutoff:]), {"1"})

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for extended transport")
    def test_literal_support_and_transport(self):
        for word, ordinal in (("001110110", 1), ("1000010110", 0)):
            b = axle.layout(word, "11", ordinal, margin=5)
            alt = word[:b.lane]+str(1-int(word[b.lane]))+word[b.lane+1:]
            other = axle.layout(alt, "11", ordinal, margin=5)
            self.assertEqual(b.row.start, other.row.start)
            self.assertEqual([i+b.row.start+b.origin for i, (u, v) in enumerate(
                zip(b.row.data, other.row.data, strict=True)) if u != v], [-2, -1])
            bare = axle.layout(word, "11", ordinal, margin=5, capped=False)
            windows = [(b.time+12*k, b.port-8*k, 16) for k in (0, 1, 3, 7, 50, 101)]
            _, states = sample(b.row, windows)
            self.assertEqual(states, sample(bare.row, windows)[1])
            self.assertEqual([int(v[::-1], 2) for v in states],
                             [0x9D36 if word[b.lane] == "1" else 0x8710]*len(windows))
            _, forward = axle.replay(word, "11", ordinal=ordinal, margin=5)
            _, trial = axle.replay(word, "11", ordinal=ordinal, margin=5, edit=True)
            self.assertEqual(forward.reports, word[b.lane] == "1")
            self.assertNotEqual(forward.reports, trial.reports)


if __name__ == "__main__":
    unittest.main()
