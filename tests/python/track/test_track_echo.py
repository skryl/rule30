import itertools
import random
import re
import unittest

from research.track.echo.track_echo import PITCH, decisions, receive, retained


class EchoTests(unittest.TestCase):
    def test_exhaustive_short_histories(self):
        phase = {"A": 26, "B": 23, "X": 8}
        for n in range(9):
            for symbols in itertools.product(phase, repeat=n):
                word = "".join(symbols)
                times = [35*j+phase[x] for j, x in enumerate(symbols)]
                for regex, mode in (("ABA", False), ("AB+A", True)):
                    match = re.search(regex, word)
                    expected = match.end()-1 if match else None
                    self.assertEqual(receive(times, tolerant=mode), expected)

    def test_duplicate_and_drop(self):
        for count in (1, 2, 3, 71, 142, PITCH):
            direct, echo = decisions("010", "00000", 320, lambda _: range(count))
            self.assertEqual(direct, 220 if count == 1 else None)
            self.assertEqual(echo, 220)
            self.assertEqual(decisions("010", "00100", 320, lambda _: range(count)),
                             (None, None))

    def test_changing_coverage(self):
        rng = random.Random(143)
        for payload in ("1", "10", "010", "11001"):
            for bits in itertools.product("01", repeat=3):
                word = "".join(bits)
                seq = decisions(payload, word, 270, lambda _: [0])
                self.assertEqual(seq[0], seq[1])
                subset = lambda _: rng.sample(range(PITCH), rng.randint(1, PITCH))
                self.assertEqual(decisions(payload, word, 270, subset)[1], seq[1])

    def test_lost_entire_high(self):
        with self.assertRaises(ValueError):
            list(retained("010", "0", 150, lambda j: [0] if j != 10 else []))
        for bad in ([-1], [4, 4], [8, 7]):
            with self.assertRaises(ValueError):
                receive(bad)
