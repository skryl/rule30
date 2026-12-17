"""Finite cone checks of both long prefixes and the changed promotion."""
from unittest import TestCase

from research.compass_queue.flare_relay.compass_queue_flare_relay import (
    HEADER, LEFT, PHASES, PROGRAM, encode, read_prefix, replay, tape, upper, wire,
)
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample


class TestQueueFlareRelay(TestCase):
    def test_layout(self):
        self.assertEqual(HEADER, 55)
        self.assertEqual(len(PHASES), 143)
        self.assertEqual(next(i for i in range(1, 5) if evolve(HEADER, i) == HEADER), 4)
        for m in range(5):
            for b in (0, 1):
                w = tape(m, b)
                row = encode(w)
                t = len(w)-1
                self.assertEqual((row.start, row.left, row.right), (9, LEFT, "0"))
                self.assertEqual(len(row.data), 44+103*t)
                self.assertEqual(row.data.rfind("1")+9, 51+103*t)
                self.assertEqual(wire(w), ("101", "010")[b])
                self.assertEqual(upper(wire(w)), (0x143B041, 0x142E86E)[b])

    def test_entry(self):
        for b in (0, 1):
            w = tape(3, b)
            t = len(w)-1
            windows = [(u, 9-143, 143+43+104*t) for u in range(t+1)]
            _, data = sample(encode(w), windows)
            for u, bits in enumerate(data):
                self.assertEqual(read_prefix(bits), (3, b, u))

    def test_empty(self):
        x = replay("")
        self.assertEqual((x.first_mark_step, x.first_low_pair, x.first_alarm), (None,)*3)

    def test_live_and_generated(self):
        for m in (0, 1, 4, 8):
            t = 3*(m+1)
            off = replay(tape(m, 0))
            on = replay(tape(m, 1))
            self.assertEqual((off.prefix, on.prefix), (t, t))
            self.assertEqual((off.pair_writes, on.pair_writes), (m+1, m+1))
            self.assertEqual((off.tap_transition, on.tap_transition), ("10", "10"))
            self.assertEqual((off.first_mark_step, off.first_low_pair, off.first_alarm), (None,)*3)
            self.assertEqual((on.first_mark_step, on.first_low_pair, on.first_alarm),
                             (t+1, 16+19*t, 205+209*t))

    def test_diagnostic(self):
        for m in (0, 3):
            t = 3*(m+1)
            x = replay(tape(m, 1), True)
            self.assertEqual((x.first_low_pair, x.first_alarm), (48+19*t, 557+209*t))

    def test_alias(self):
        self.assertEqual(encode("0101"), encode("0011"))
        self.assertEqual(list(PROGRAM.states("0101", 1))[-1], (1, "101"))
        with self.assertRaises(ValueError):
            replay("0101")

    def test_bad_input(self):
        for word in ("1", "1011", "0010", "101a"):
            with self.assertRaises(ValueError):
                replay(word)
        for word in ("", tape(1, 0)):
            with self.assertRaises(ValueError):
                replay(word, True)
