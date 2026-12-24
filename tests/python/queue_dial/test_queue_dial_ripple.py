import unittest

from research.general.rule30.rule30 import Program, words
from research.queue_dial.ripple.queue_dial_ripple import (
    Chain, ColorLane, Pop, Scout, Station, Stream, Visit, replay,
)


class Ripple(unittest.TestCase):
    def test_filters(self):
        for phase in range(3):
            station = Station(phase)
            for n in range(1, 4097):
                order = (n & -n).bit_length()-1
                forward, match = station.observe((order+phase) % 3)
                self.assertEqual((forward, match), (n % 2 == 0, n % 4 == 2))

    def test_from_steady_raw_field(self):
        for pole in (0, -6, -52):
            scout, lane, stream = Scout(pole), ColorLane(), Stream()
            steps = 1600
            gates = Chain()
            bits = 1
            seen = {}
            for t in range(steps+1):
                stream.advance(bits)
                shade = lane.advance(scout, stream, t)
                scout.advance(pole+t >= 0 and bits >> (pole+t) & 1, stream, t)
                for q, mark in gates.advance(shade).items():
                    seen[t, q] = mark
                bits ^= (bits << 1) | (bits << 2)
            expected = {}
            for q in range(12):
                stride = 6 << q
                for i, t in enumerate(range(stride-pole+q, steps+1, stride), 1):
                    expected[t, q] = i % 4 == 2
            self.assertEqual(seen, expected)

    def test_ungated_lookup_fails_without_history(self):
        test = Station(0)
        seen = []
        for n in range(1, 17):
            c = ((n & -n).bit_length()-1) % 3
            seen.append(test.observe(c))
        # Colors at both 2 and 16 are one, but only 2 selects this site.
        self.assertEqual(seen[1], (True, True))
        self.assertEqual(seen[15], (True, False))

    def test_round_trip_cancellation(self):
        for q in range(8):
            for high in (False, True):
                start = 6*(2 << q)
                target = start+(6 if high else 30)*(2 << q)
                chain = Chain()
                for tick in range(1, target+1):
                    a, r = divmod(tick, 6)
                    c = None if r else ((a & -a).bit_length()-1) % 3
                    marks = chain.advance(c)
                    if tick == start:
                        pop = Pop(high, marks)
                    if tick > start:
                        self.assertEqual(pop.advance(marks), tick == target)
                self.assertEqual(pop.cursor, q)

    def test_short_words(self):
        for w in words(2):
            _, visits, _, _ = replay(Program(("",)), w, 900, stride=31)
            self.assertEqual([v.answer for v in visits], [*w, "halt"])

    def test_generated_low_full_history(self):
        _, visits, total, used = replay(Program(("0",)), "1", 800)
        self.assertEqual(visits, [Visit(54, "1"), Visit(294, "0"), Visit(774, "halt")])
        self.assertEqual((total, used), (775, 7))

    def test_generated_support(self):
        for rule, a, b in (("01", 2598, 3078), ("10", 1926, 2310)):
            _, visits, _, used = replay(Program((rule, "", "")), "1", 6200, stride=61)
            self.assertEqual(visits, [Visit(54, "1"), Visit(a, rule[0]),
                                      Visit(b, rule[1]), Visit(6150, "halt")])
            self.assertEqual(used, 10)
