import itertools
import os
import unittest

from research.double_relay_bobbin_track.seven_pendulum.double_relay_bobbin_track_seven_pendulum import (
    BYPASS, LABELS, MARK, OPEN, PAIR, PHASES, SLOT, advance, replay, table,
)
from research.tag_relay_apex.overview.tag_relay_apex_return import turn


class PendulumTests(unittest.TestCase):
    def test_columns(self):
        for state, i in enumerate(LABELS):
            for site in (11, 20):
                self.assertEqual(PHASES[i] >> site & 1, state >= 2)
        self.assertEqual(7*SLOT, 7340032)
        self.assertEqual(SLOT+MARK, 1064255)

    def test_choices(self):
        for code in itertools.permutations(range(7), 2):
            for phase in range(7):
                mapping = table(code, phase)
                for state, i in enumerate(LABELS):
                    for b in (0, 1):
                        j = BYPASS[i] if i in BYPASS else OPEN[i][b]
                        final = mapping[j]
                        for _ in range(4):
                            final = turn(1240, final)
                        expected = advance(code, phase, state, b)
                        self.assertEqual(final, LABELS[expected])
                        self.assertEqual(expected >= 2, state < 2)
                        self.assertEqual(j == 5, state == 4)

    def test_even_samples(self):
        for bits in itertools.product((False, True), repeat=12):
            state, previous = 0, None
            for m, b in enumerate(bits):
                phase = m*SLOT % 7
                self.assertEqual(state >= 2, m % 2)
                state = advance(PAIR, phase, state, b)
                if m % 2 == 0:
                    self.assertEqual(state == 4, b and (previous, phase) == PAIR)
                    if b:
                        previous = phase

    def test_reports_reset(self):
        state = 0
        reports = []
        for m in range(120):
            phase = m*SLOT % 7
            if state == 4:
                reports.append(m)
            state = advance(PAIR, phase, state, True)
        self.assertEqual(reports, list(range(3, 120, 14)))

    @unittest.skipUnless(os.environ.get("TRACK_PENDULUM_FULL"), "three million-tick turns")
    def test_raw(self):
        for value in (True, False):
            trace = replay(value)[1]
            self.assertEqual([s >= 2 for _, s, _, _, _ in trace], [False, True]*2)
            self.assertEqual(trace[0][3], "11" if value else "01")
            self.assertEqual(trace[1][1], 3 if value else 2)
            self.assertEqual(trace[2][1], int(value))
            self.assertEqual(trace[-1][-1], value and trace[2][3] == "11")


if __name__ == "__main__":
    unittest.main()
