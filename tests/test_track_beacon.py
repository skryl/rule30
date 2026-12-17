import unittest

from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.general.rule30.rule30 import Row, words
from research.track.beacon.track_beacon import MARKERS, age, code, distance, replay, source, transit, walk


class TrackBeacon(unittest.TestCase):
    def test_physical_strip(self):
        sample = Row('11', -1)
        for t in range(25):
            cells = list(sample.cone(t-32, t, t))[-1]
            row = walk(3, t)
            self.assertEqual(tuple((row >> j) & 1 for j in range(33)), cells[::-1])
        self.assertEqual([distance(j) for j in range(15)],
                         [1, 4, 5, 7, 8, 10, 16, 17, 25, 26, 28, 30, 35, 37, 38])

    def test_header_and_motion(self):
        for payload in words(2):
            for tape in words(5):
                small = code(payload, tape) % (1 << 15)
                b = int(tape.startswith("1"))
                self.assertEqual(small, MARKERS[min(len(tape), 5)]+16384*b)
                if tape:
                    v = track(payload).program.rules[0] if b else ""
                    now = age(0, payload, tape, 18)
                    self.assertEqual(now+transit(0, payload, len(tape), b, v, 18),
                                     age(1, payload, tape[1:]+v, 18))

    def test_legal_prefix(self):
        for word in ("0", "1"):
            raw = list(source("10", word, 1))
            samples = list(replay("10", encode(word), 1))
            self.assertEqual(len(samples), 2)
            for r, tape in zip(samples, raw):
                self.assertEqual(r.marks, "11111")
                self.assertEqual(r.head, int(tape[0]))
                self.assertEqual(r.size, len(tape))
                self.assertEqual(r.residue, age(r.k, "10", tape, 18) % (1 << 18))

    def test_one_ray(self):
        for payload in ("", "011"):
            samples = list(replay(payload, "0000", 4, countdown=True))
            self.assertEqual([r.marks for r in samples], ["11110", "1110", "110", "10", "0"])
            for r in samples:
                self.assertEqual(r.residue, age(r.k, payload, "0"*r.size, 14) % (1 << 14))
                self.assertEqual(distance(3*(r.k+r.size)+1), 37)

    def test_source(self):
        self.assertEqual(len(list(source("10", "1", 60))), 49)
        for payload in words(2):
            for word in words(3):
                states = list(source(payload, word, 256))
                if word and not states[-1]:
                    self.assertEqual(states[-5:], ["0000", "000", "00", "0", ""])
                    self.assertTrue(all(len(u) > 4 for u in states[:-5]))


if __name__ == '__main__':
    unittest.main()
