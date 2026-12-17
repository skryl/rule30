import itertools
import os
import unittest

from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import highs
from research.double_relay_bobbin_track.seven_spare.double_relay_bobbin_track_seven_spare import (
    BYPASS, MARK, OPEN, PAIR, SLOT, WIDTHS, advance, encode, listen, replay,
    table, tag, transmit,
)
from research.tag_relay_apex.overview.tag_relay_apex_return import turn


class SpareTests(unittest.TestCase):
    def test_slots(self):
        for code in itertools.permutations(range(7), 2):
            for phase in range(7):
                mapping = table(code, phase)
                labels = {encode(code, phase, s) for s in range(5)}
                self.assertEqual(labels, set(OPEN) | set(BYPASS))
                for state in range(5):
                    i = encode(code, phase, state)
                    for b in (0, 1):
                        j = BYPASS[i] if i in BYPASS else OPEN[i][b]
                        final = mapping[j]
                        for _ in range(4):
                            final = turn(1240, final)
                        expected = advance(code, phase, state, b)
                        self.assertEqual(final, encode(code, (phase+SLOT) % 7, expected))
                        if not b or i in BYPASS:
                            self.assertEqual(expected, state)
                        self.assertEqual(j == 5, state == 4)

    def test_signal_language(self):
        for values in itertools.product((0, 4, 1), repeat=8):
            state = 0
            hits = 0
            before = None
            for phase in values:
                hits += (before, phase) == PAIR
                before = phase
                state = advance(PAIR, phase, state, True)
                self.assertEqual(state == 4, hits >= 2)
                self.assertEqual(state >= 2, hits >= 1)
                if state != 4:
                    self.assertEqual(state % 2, int(phase == 0))

    def test_clocks_and_blackouts(self):
        for lit, shared in itertools.product((False, True), repeat=2):
            code = PAIR if shared else (4, 0) if lit else (1, 6)
            for w, success in (("0", True), ("00000000001", False)):
                dates = [transmit(t, literal=lit, shared=shared, distance=i**2)
                         for i, t in enumerate(highs("001", w, 1350, literal=lit))]
                self.assertEqual(list(listen(dates, code))[-1][-1] == 4, success)
                # Compress quiet turns while preserving every phase and leaving
                # room for one inserted pulse of any phase before each high.
                dates = [SLOT*(14*(i+1)+(t//SLOT) % 7) for i, t in enumerate(dates)]
                for cold in (0, 3):
                    for a in range(cold, 15):
                        # Leave a terminal suffix with many more than two intact pairs.
                        for b in range(a, 20):
                            surviving = dates[cold:a]+dates[b:]
                            states = list(listen(surviving, code))
                            self.assertEqual(states[-1][-1] == 4, success)
                            # A single erroneous slot may also be inserted inside.
                            for delta in range(7):
                                noise = dates[a]-SLOT*(7-delta)
                                noisy = dates[cold:a]+[noise]+dates[b:]
                                states = list(listen(noisy, code))
                                self.assertEqual(states[-1][-1] == 4, success)

    def test_two_losses_can_fool(self):
        for lit in (False, True):
            t = list(highs("001", "00000000001", 1600, literal=lit))
            dates = [transmit(v, literal=lit, shared=True) for i, v in enumerate(t)
                     if i not in (1, 8)]
            self.assertEqual(list(listen(dates))[-1][-1], 4)

    def test_validation_and_pin(self):
        for code in ((1, 1), (0, -1), (1, 7)):
            with self.assertRaises(ValueError):
                table(code, 0)
        for dates in ((1,), (-SLOT,), (SLOT, SLOT), (SLOT, 0)):
            with self.assertRaises(ValueError):
                list(listen(dates))
        for i in OPEN:
            diff = [WIDTHS[i]+k for k, (x, y) in enumerate(zip(tag(i, 0), tag(i, 1)))
                    if x != y]
            self.assertEqual(diff, [40])
        self.assertEqual(2*SLOT+MARK, 2112831)

    @unittest.skipUnless(os.environ.get("TRACK_SPARE_FULL"), "two million-tick turns")
    def test_raw_alarm(self):
        self.assertEqual(replay(True)[1], [(0, 2, 6, "11", False), (4, 3, 9, "11", False),
                                           (1, 4, 4, "00", True)])
        self.assertEqual(replay(False)[1], [(0, 2, 6, "01", False), (4, 2, 6, "11", False),
                                            (1, 2, 6, "11", False)])

    @unittest.skipUnless(os.environ.get("TRACK_SPARE_FULL"), "million-tick turns")
    def test_raw_bypasses(self):
        self.assertEqual(replay(False, state=0, turns=1)[1],
                         [(0, 0, 5, "01", False), (4, 0, 8, "00", False)])
        self.assertEqual(replay(True, state=0, turns=1)[1],
                         [(0, 0, 5, "11", False), (4, 1, 5, "01", False)])
        self.assertEqual(replay(True, state=1, turns=1)[1],
                         [(0, 1, 8, "00", False), (4, 1, 5, "01", False)])
        self.assertEqual(replay(True, state=4, turns=1)[1],
                         [(0, 4, 4, "00", True), (4, 4, 4, "00", True)])


if __name__ == "__main__":
    unittest.main()
