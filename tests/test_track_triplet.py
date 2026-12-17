import itertools
import unittest

from research.track_chime.overview.track_chime import delay
from research.track.triplet.track_triplet import highs, reports, step


class TripletTests(unittest.TestCase):
    def test_both_outcomes_and_late_entry(self):
        for word, expected in (("00000", [220, 260, 300]), ("00100", [])):
            seq = list(highs("010", word))
            for offset in (None, delay(word)):
                hits = [seq[j][0] for j in reports((t for _, t in seq), offset=offset)]
                self.assertEqual(hits, expected)
            if expected:
                cycle = [t for j, t in seq if j >= 200]
                self.assertEqual([(t + delay(word)) % 35 for t in cycle[:12]],
                                 [26, 23, 26, 8] * 3)
                for offset in (None, delay(word)):
                    for start in range(4):
                        self.assertTrue(list(reports(cycle[start:start+6], offset=offset)))
                    self.assertFalse(list(reports(cycle[1:6], offset=offset)))

    def test_all_phases(self):
        for phases in itertools.product(range(35), repeat=3):
            state = 0
            for p in phases:
                state, match = step(state, p)
            self.assertEqual(match, phases == (26, 23, 26))
        self.assertEqual(list(reports([26, 58, 61, 93, 96], offset=0)), [2, 4])

    def test_delay_and_large_gaps(self):
        for shift in (0, 18, 35, 1 << 4000):
            for phases in ((0, 32, 0), (1, 33, 1), (26, 23, 26), (26, 23, 25)):
                dates = [shift + (35 << (1000*i)) + ph for i, ph in enumerate(phases)]
                self.assertEqual(list(reports(dates)), [2] if phases[-1] == phases[0] else [])

    def test_no_false_ten_command_steps(self):
        for payload in ("00", "0", "1", "10", "000", "101", "0011", "10101"):
            for bits in itertools.product("01", repeat=4):
                word = "".join(bits)
                events = list(highs(payload, word, 250))
                for offset in (None, delay(word)):
                    for i in reports((t for _, t in events), offset=offset):
                        a, b, c = [j for j, _ in events[i-2:i+1]]
                        self.assertEqual((b-a, c-b), (10, 10))

    def test_required_order(self):
        for dates in ([-1], [26, 26], [26, 58, 27]):
            with self.assertRaises(ValueError):
                list(reports(dates))
