import itertools
import unittest

from research.double_relay_bobbin_track.latch_bell.double_relay_bobbin_track_latch_bell import (
    Listener, SILENCE, UNIT, replay, sample, unpack,
)
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock
from research.general.rule30.rule30 import words


class BellTests(unittest.TestCase):
    def test_all_slots(self):
        self.assertEqual(len({sample(m, True) for m in range(7)}), 7)
        for m in range(7):
            self.assertEqual(unpack(sample(m, True)), UNIT*m % 7)
            self.assertEqual(unpack(sample(m, False)), SILENCE)

    def test_prefix_listener(self):
        # Include overlaps and quiet returns in all three clock scales.
        for u, pattern in itertools.product((1, 2, 4), itertools.product((1, 3, 4), repeat=7)):
            sequence = (1,) + pattern
            receiver = Listener()
            self.assertFalse(receiver.observe(sample(4, False)))
            self.assertFalse(receiver.observe(sample(5, True)))
            for i, d in enumerate(sequence):
                self.assertFalse(receiver.observe(sample(i % 7, False)))
                hit = receiver.observe(sample((4*u*d) % 7, True))
                self.assertEqual(hit, sequence[max(0, i-3):i+1] == (4, 3, 3, 4))

    def test_pair(self):
        expected = {"00000": [240, 280, 320, 360, 400], "00100": []}
        for word, alarms in expected.items():
            visits = list(replay("010", word))
            self.assertEqual([e.command for e in visits if e.alarm], alarms)
            self.assertEqual(visits[1].unit, 4)

    def test_high_dates_and_causes(self):
        units = set()
        for payload in (p for p in words(3) if len(p) == 3):
            for suffix in words(4):
                word = "00" + suffix
                visits = list(replay(payload, word, 320))
                heads = [(j, p.read) for j, p in enumerate(clock(payload, word, 320))
                         if p.head == "1"]
                self.assertEqual([e.command for e in visits], [j for j, _ in heads])
                self.assertEqual([j for j, _ in heads[:2]], [0, 8])
                digits = []
                for i in range(1, len(visits)):
                    prev, cur = visits[i-1:i+1]
                    u = cur.unit
                    units.add(u)
                    self.assertEqual(u, pow(2, 8*len(word)+1, 7))
                    self.assertEqual(cur.date-prev.date,
                                     (heads[i][1]-heads[i-1][1]) << (8*len(word)+1))
                    self.assertEqual(unpack(cur.sample), (cur.date-prev.date) % 7)
                    j, d = prev.command, cur.command-prev.command
                    self.assertIn(d, range(6, 15))
                    if d == 6:
                        self.assertEqual(j % 4, 2)
                    if j % 4 < 2:
                        self.assertTrue(8 <= d+j % 2 <= 11 or (j % 8 >= 4 and d+j % 2 == 14))
                    weight = (1, 1, 6, 6, 1, 5, 0, 0)[j % 8]
                    digits.append((4*(1+weight)+12*(d-1)) % 7)
                    self.assertEqual(unpack(cur.sample)*u*u % 7, digits[-1])
                    self.assertEqual(cur.alarm, digits[-4:] == [4, 3, 3, 4])
                    if cur.alarm:
                        a, b, c, d, e = [k for k, _ in heads[i-4:i+1]]
                        self.assertTrue(b-a == c-b == 10 or d-c == e-d == 10)
        self.assertEqual(units, {1, 2, 4})

    def test_preconditions(self):
        for payload, word in (("", "000"), ("010", "01"), ("010", "1")):
            with self.assertRaises(ValueError):
                list(replay(payload, word))
