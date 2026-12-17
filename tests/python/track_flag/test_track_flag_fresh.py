"""Fresh startup on ordinary traces and spliced matched epoch windows."""

import unittest

from research.compass_queue.overview.compass_queue import body, encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_flag.fresh.track_flag_fresh import FreshPocket, FreshSolo
from research.track_flag.recall.track_flag_pocket import Pocket
from research.track_flag.slate.track_flag_slate import Reader, address, log2, packet, signal
from research.track_flag.slate.track_flag_slate_replay import block, square, window
from research.track_pair_read.overview.track_pair_read_serial import panel


def train(word):
    """Place the Lean calibration proposal at side four."""
    r = 8**4
    x = body(word)+r*(63+r*7)
    return (1 << 256)+(x << 8)


def splice(program, start, slots):
    """Replay reduced marker windows with no receiver resets.

    Each enabled epoch keeps T-4 through T-1, the last 36 or 37
    zeros of its quiet band and F through F+6. Long coasts are
    omitted. The complete ordinary-tick theorem is checked in Lean.
    """
    board = panel(program)
    result = []
    for i in slots:
        head, m, tail = window(board, start+i)
        result.extend(head+(0,)*(36+m % 2)+tail)
    return tuple(result)


def fresh(program, stream):
    c = FreshPocket(program)
    buf = FreshSolo(program)
    state = c.initial
    reports = []
    for t, b in enumerate(stream):
        state, hit = c.step(state, b)
        if hit != buf.read(b):
            raise AssertionError(f"disagreement at local tick {t}")
        if hit:
            reports.append(t)
    return reports


class FreshTest(unittest.TestCase):
    def test_unsafe_mid_packet(self):
        # The table cycles 1 -> 001 -> 01 -> 1. Both old readers, when
        # started at payload slot nine, falsely accept after sixteen bits.
        p = Program(("001",))
        self.assertEqual([w for _, w in p.states("1", 3)], ["1", "001", "01", "1"])
        start = block(["1", "", "", ""])
        trace = splice(p, start, range(9, 25))
        old = Reader(p)
        c = Pocket(p)
        state = c.initial
        alarms = []
        for t, b in enumerate(trace):
            state, hit = c.step(state, b)
            self.assertEqual(old.read(b), hit)
            if hit:
                alarms.append(t)
        self.assertEqual(alarms, [len(trace)-1])
        self.assertEqual(fresh(p, trace), [])

    def test_phase(self):
        p = Program(("000",))
        start = train("1")
        self.assertEqual([signal(start+i) for i in range(64, 80)], [0]*6+[1]*10)
        for i in range(16):
            trace = splice(p, start, range(i, 80))
            c = FreshPocket(p)
            state = c.initial
            for b in trace:
                state, hit = c.step(state, b)
                self.assertFalse(hit)
            # Ten waiting states precede the failed, empty active state.
            self.assertEqual(state % c.width, 10)

    def test_any_marker_tick(self):
        p = Program(("000",))
        train_block = splice(p, train("1"), range(256))
        success = splice(p, square(p, "1", 4), range(256))
        # Slot 70 is the first of the ten ones. Missing the opening by
        # one tick skips it. A later calibration always restores lock.
        size = len(train_block)//256
        trace = train_block+success+train_block+success
        for u in range(size):
            r = 70*size+u
            hits = fresh(p, trace[r:])
            expected = [len(trace)-1-r]
            if u == 0:
                expected.insert(0, len(trace)//2-1-r)
            self.assertEqual(hits, expected, u)

    def test_divergent_after_sync(self):
        p = Program(("001",))
        training = splice(p, train("1"), range(256))
        other = splice(p, block(["1", "", "", ""]), range(256))
        for first in (0, 5, 31, 77):
            self.assertFalse(fresh(p, training[first:]+other+training+other))

    def test_ordinary_trace(self):
        p = Program(("001",))
        b = log2(panel(p).P)
        _, trace = sample(encode(p, "1"), [(t, address(b, t), 1) for t in range(512)])
        for first in (0, 1, 37, 96, 255, 499, 511):
            self.assertFalse(fresh(p, map(int, trace[first:])))

    def test_packet_positions(self):
        # Ordinary fields use three octal digits. The first packet has
        # an even old-tail digit. A last packet has both data digits zero.
        possible = set(range(1024))
        possible.update(1536+64*b+8*a+h for b in range(8)
                        for a in (0, 4, 6) for h in (0, 4, 6))
        possible.update(2048+h for h in range(8))
        possible.update(packet(0, h, 0) for h in (0, 4, 6))
        for z in possible:
            bits = f"{z:016b}"
            self.assertNotIn("1"*10, bits[:-1])
        self.assertTrue(any(f"{z:016b}".endswith("1"*10) for z in possible))

    def test_bounds(self):
        c = FreshPocket(Program(("001",)))
        for n, bits in ((55653601027071032, 74), (32985373999160, 63)):
            self.assertEqual((46*(10+4099*(9+n))-1).bit_length(), bits)
        for state, bit in ((c.count, 0), (-1, 1), (0, 2)):
            with self.assertRaises(ValueError):
                c.step(state, bit)
