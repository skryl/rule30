import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import body, header
from research.compass.tally.compass_tally import Board
from research.general.rule30.rule30 import Program, words
from research.track_chime.overview.track_chime import Gaps, delay, highs, listen
from research.track.signal.track_signal import encode, table, trace


class Chime(unittest.TestCase):
    def test_cases(self):
        for word, expected in [
                ("00000", [160, 170, 180, 190]),
                ("000", [78, 90, 100, 110]),
                ("0", [0, 10, 20, 30]),
                ("00100", [])]:
            events = list(highs("00100", word, 1200))
            dates = [t for _, t in events]
            for offset in (None, delay(word)):
                hit = listen(dates, offset=offset)
                if expected:
                    self.assertEqual([i for i, _ in events[hit-3:hit+1]], expected)
                else:
                    self.assertIsNone(hit)
            self.assertEqual(listen(dates), listen(t+10**1000 for t in dates))

    def test_raw(self):
        for p in words(3):
            if not p:
                continue
            scale = Board(0, header(Program(table(p)))).P
            self.assertEqual(scale, 1 << (192*len(p)+92))
            self.assertEqual(scale % 35, 11)
            for w in words(3):
                initial = body(encode(w))+1
                self.assertEqual(delay(w), 11*initial % 35)
                pulses = list(highs(p, w, 240))
                actual = []
                for i, remaining in trace(p, w, 240):
                    if remaining.startswith("1"):
                        rank = (body(remaining)+4) << (3*i)
                        actual.append((i, scale*(rank-initial)))
                self.assertEqual(pulses, actual)
                for offset in (None, delay(w)):
                    n = listen((t for _, t in pulses), offset=offset)
                    if n is not None:
                        a, b, c = [i for i, _ in pulses[n-2:n+1]]
                        self.assertEqual((b-a, c-b), (10, 10))

    def test_matcher(self):
        for diffs in product((1, 3, 17, 32), repeat=5):
            dates = [0]
            for d in diffs:
                dates.append(dates[-1]+d)
            n = next((i+3 for i in range(3)
                      if diffs[i] in (17, 32) and diffs[i+1:i+3] == (3, 32)), None)
            self.assertEqual(listen(dates), n)
        for phases in product((0, 6, 23, 26), repeat=5):
            n = next((i+3 for i in range(2)
                      if phases[i] in (6, 26) and phases[i+1:i+4] == (23, 26, 23)), None)
            self.assertEqual(listen((35*i+p for i, p in enumerate(phases)), offset=0), n)
        g = Gaps()
        for d in (0, 32, 3, 32, 14, 1, 1):
            g.wait(d)
            g.pulse()
        self.assertTrue(g.latched)
        with self.assertRaises(ValueError):
            listen([0, 0])
        with self.assertRaises(ValueError):
            g.wait(-1)
