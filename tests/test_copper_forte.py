from itertools import product
from unittest import TestCase

from research.copper.chant.copper_chant import age
from research.copper.forte.copper_forte import interval, span
from research.copper.scale.copper_scale import appointment
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay_bobbin_track.mirror.double_relay_bobbin_track_mirror import input_word
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.track.beacon.track_beacon import distance, walk


class TestForte(TestCase):
    def test_census(self):
        for x, y in (*product(range(6), repeat=2), (23, 64), (64, 23), (97, 97)):
            box = interval(input_word(x, y))
            self.assertEqual(box, interval(input_word(y, x)))
            self.assertEqual(box.writing, box.phase_five+7)
            self.assertEqual(box.writing % 8, 4)
            self.assertEqual(box.count, 327694+524304*(1 << min(x, y))+2)
        self.assertEqual(interval(input_word(0, 1)).length, 87824831794914464)

    def test_literal_overlap(self):
        for payload, depth, n in product(("0", "101"), range(3), (9, 13, 17)):
            p = latch(payload).program
            for block in ("0101", "1010", "0001", "1100"):
                w = (block*n)[:n]
                full = "".join(b*(1 << depth) for b in w)
                reduced = w[::2]
                start = 40*((1 << depth)-1)*n+20*n
                states = list(p.states(encode(full), start+8*len(reduced)))
                for i in range(2, len(reduced), 2):
                    if reduced[i] == "1":
                        continue
                    j = start+8*i
                    k = j-7
                    phase, u = states[j]
                    length = span(len(reduced), i, reduced[:i].count("1"), len(payload))
                    self.assertEqual((phase, u[0], len(u)), (4, "1", length))
                    self.assertEqual(len(states[j+1][1]), length+11)
                    unit = 1 << (j+length)
                    initial = age(0, encode(full))
                    self.assertLess(age(j, u)-initial, 16*unit)
                    latest = 16*unit+(4 << k)-1
                    self.assertLess(259*latest+332, age(j+1, states[j+1][1])-initial)

    def test_periodic_retiming(self):
        for k in range(3, 10):
            pos = distance(k+1)
            state, series = 3, []
            for _ in range(4 << k):
                series.append(state >> pos & 1)
                state = walk(state, 1)

            def f(t):
                return series[t % len(series)]

            for shift in range(1, 2 << k):
                ages = (17, 17+shift)
                first = appointment(f, k, ages, 1 << (4*k+30))
                unit = 1 << (k+7+11)
                t = 16*unit + first % (4 << k)
                self.assertEqual(tuple(f(t+a) for a in ages), (0, 1))
                self.assertLess(t, 17*unit)
