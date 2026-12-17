from itertools import product
from unittest import TestCase

from research.copper.minuet.copper_minuet import heads, intervals
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.track.clock.track_clock import schedule


class TestMinuet(TestCase):
    def test_script_residues(self):
        self.assertEqual((12885098495 % 5, 12885098495 % 7), (0, 3))

    def test_exact_halves(self):
        # The small payloads have Script's two length residues.
        n = 280
        for payload in ("0000000000", "1111111111", "1010010010"):
            p = latch(payload).program
            for width in range(1, 6):
                for word in map("".join, product("01", repeat=width)):
                    stream = list(schedule(p, word, n))
                    states = list(p.states(encode(word), n))
                    want = [j for j, (phase, tape) in enumerate(states)
                            if j+20 < n and phase in (0, 4) and tape == "10000000"]
                    self.assertTrue(all(j % 20 == 0 for j in want))
                    self.assertEqual(list(heads(x.head for x in stream[:-1])), want)
                    self.assertEqual(list(intervals(x.launch for x in stream)), want)
                    # An unknown midstream origin still works on the gap reader.
                    self.assertEqual(list(intervals(x.read for x in stream[7:])),
                                     [j-7 for j in want if j >= 7])

    def test_phase_required_for_raw_heads(self):
        p = latch("1111111111").program
        stream = list(schedule(p, "1", 23))
        self.assertEqual((stream[1].head, stream[21].head), ("1", "1"))
        self.assertEqual(list(intervals(x.read for x in stream)), [])
        self.assertEqual(list(heads(x.head for x in stream)), [])

    def test_strict_clock(self):
        with self.assertRaises(ValueError):
            list(intervals([21, 21]))
