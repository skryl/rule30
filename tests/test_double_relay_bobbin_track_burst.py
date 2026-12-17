"""Command-by-command oracle and independent eight-phase burst checks."""
import random
import unittest
from collections import deque

from research.double_relay_bobbin_track.burst.double_relay_bobbin_track_burst import (
    Observation, Train, example, observe, predict, protect, threshold,
)
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout, Row
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import chunks, initial
from research.double_relay_bobbin_track.twin.double_relay_bobbin_track_twin import EXAMPLE, State, rows, initial as twin
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track


def naive(rules, seed, generations, width, lost, after):
    tape = deque(seed)
    t = count = 0
    longest = first = None
    for _ in range(generations):
        for _ in range(len(tape)):
            bit = tape.popleft()
            if bit == "1":
                tape.extend(rules[t % 8])
            if t % 8 == 4:
                count = count+1 if t >= after and t not in lost and bit == "1" else 0
                if count and (longest is None or count > longest.length):
                    longest = Train(t-8*(count-1), count)
                if count == width and first is None:
                    first = Train(t-8*(width-1), width)
            t += 1
    return Observation(t, first, longest, not tape)


class BurstTests(unittest.TestCase):
    def test_literal_queue(self):
        rng = random.Random(724)
        for _ in range(200):
            def word(n):
                return "".join(rng.choice("01") for _ in range(rng.randrange(n)))
            rules = tuple(word(7) for _ in range(8))
            seed = word(45)
            args = (rules, seed, 5, rng.randrange(1, 5),
                    [rng.randrange(90) for _ in range(20)], rng.randrange(70))
            self.assertEqual(observe(*args), naive(*args))

    def test_raw_stop(self):
        b, width, tail, result = example()
        self.assertEqual((b, width), (16, 658))
        self.assertEqual(tail, Train(740095500, 4377))
        self.assertEqual(result, Observation(740270560, Train(10504100, 658),
                                             Train(10557572, 10798), True))
        # The guaranteed train is later than some valid early detections.
        self.assertEqual(example(late=True)[3].longest, tail)

    def test_arbitrary_suppression(self):
        for d, lost in ((0, 5), (1, 8)):
            b, width, tail, result = example(d, lost, late=True)
            start = tail.start+8*lost*width
            self.assertEqual(result.first, Train(start, width))
            self.assertGreaterEqual(result.longest.length, width)
            self.assertEqual(result.longest, Train(start, tail.length-lost*width))
            self.assertEqual(result.commands-tail.start, 40*tail.length-20)
            self.assertTrue(result.empty)

    def test_live_broadcast(self):
        layout = Layout([Row("broadcast", True, (0,), (0,))])
        word = initial(layout, (0,))
        self.assertIsNone(predict(layout, word, 8))
        p = layout.literal()
        seed = encode("".join(chunks(word, p)))
        self.assertEqual(observe(track(p).program.rules, seed, 16, threshold(layout)),
                         Observation(17870560, None, Train(11130508, 573), False))

    def test_counter_program(self):
        a = Layout(rows(EXAMPLE))
        w = twin(a, State(0, 2, 0))
        self.assertIsNone(predict(a, w, 10))
        for d in (0, 17, 10**8):
            v = protect(a, w, d)
            self.assertEqual(v.bits, w.bits+d*a.N)
            train, end = predict(a, v, 11)
            self.assertEqual(train.start % 8, 4)
            self.assertGreaterEqual(train.length, 3*v.blocks*threshold(a))
            self.assertEqual(end-train.start, 40*train.length-20)
