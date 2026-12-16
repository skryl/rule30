import itertools
import unittest

from compass_queue import body, encode
from compass_tally import evolve
from orbits import sample
from rule30 import Program
from track_flag_walk import Reader, address, date, offer, stopped
from track_pair_read import plan
from track_pair_read_clock import clock
from track_pair_read_serial import base, panel, proposal


def backward(image, width):
    """Recover one earlier moving-frame suffix with zero eastern tail."""
    old = 0
    for j in reversed(range(width)):
        old = old << 1 | ((image >> j & 1) ^ bool(old & 3))
    return old


def replay_empty_trial(program, word):
    """Use the proved phase reduction at the first genuine appointment.

    Only the periodic suffix is needed. At trial time the moving row
    on this suffix equals the header at age P*B(w)+1. Reconstruct the
    preceding six rows, then step every tick through the complete trial.
    """
    c, q = clock(program), panel(program)
    e = base(c.period, "")
    request = offer(c, e)
    assert request == (0, 1)
    t = date(c, e, request)
    m = 4*(e+1)
    origin = -2-2*m-6
    row = int(q.header[::-1], 2) << -origin
    width = len(q.header)-origin
    age = c.period*body(word)+1-6
    if age >= 0:
        row = evolve(row, age)
    else:
        for _ in range(-age):
            old = backward(row, width)
            assert evolve(old, 1) == row
            row = old
    detector = Reader()
    reports = []
    for j in range(-6, m+17):
        offset = address(program, t+j)-(t+j)-origin
        if detector.read(row >> offset & 7):
            reports.append(j)
        row = evolve(row, 1)
    return reports


class WalkTest(unittest.TestCase):
    def test_all_three_site_pairs(self):
        for old, now in itertools.product(range(8), repeat=2):
            candidates = [evolve(old | east << 3, 1) & 7 for east in range(4)]
            self.assertEqual(stopped(old, now), now not in candidates)
        for old in range(32):
            # Center speed zero. A change in the first pair forces detection.
            now = evolve(old, 1) & 7
            if (now ^ (now >> 1)) & 1:
                self.assertTrue(stopped(old >> 1 & 7, now))

    def test_opening_cones(self):
        # The earlier two or four updates end in a row of ones.
        # Recover every compatible assignment of the unknown eastern bits.
        for steps, size in ((2, 6), (4, 10)):
            for boundaries in itertools.product(range(4), repeat=steps):
                image = (1 << size)-1
                n = size
                for east in boundaries:
                    old = east
                    for j in reversed(range(n)):
                        old = old << 1 | ((image >> j & 1) ^ bool(old & 3))
                    self.assertEqual(evolve(old, 1) & ((1 << n)-1), image)
                    image, n = old, n+2
                self.assertTrue(stopped(old >> 1 & 7, evolve(old, 1) & 7))

    def test_calendar(self):
        p = Program(("",))
        c = clock(p)
        for z in ("", "0", "1", "10", "11"):
            e = base(c.period, z)
            delay, level = plan(p, proposal(z))
            self.assertEqual(offer(c, e), (delay//c.period, 1 << level))
            self.assertIsNone(offer(c, e+1))
        # Appending 00 after a single deletion exceeds the proposed length.
        c = clock(Program(("00",)))
        self.assertIsNone(offer(c, base(c.period, "11")))

    def test_never_returns(self):
        p = Program(("",))
        c = clock(p)
        self.assertEqual(address(p, 0), -8)
        for e in (0, 1, base(c.period, ""), base(c.period, "")+1, base(c.period, "1")):
            request = offer(c, e)
            t = date(c, e, request)
            m = 4*(e+1)
            pauses = {t-(5 if request else 4), t-3, *(t+m+3*i for i in range(6))}
            self.assertEqual(address(p, t)-t, -2-2*m)
            self.assertEqual(address(p, t+m)-(t+m), -3-2*m)
            for i in (t-6, t+m-1, c.period << (16*(e+2))):
                seq = [address(p, j) for j in range(i-1, i+18)]
                for j, (x, y) in enumerate(zip(seq, seq[1:]), i):
                    self.assertEqual(y-x, int(j not in pauses))

    def test_ordinary_ticks(self):
        program = Program(("0",))
        row = encode(program, "1")
        _, views = sample(row, [(t, address(program, t), 3) for t in range(256)])
        reader = Reader()
        for view in views:
            self.assertFalse(reader.read(int(view[::-1], 2)))
        self.assertEqual(reader.recent, 0)

    def test_complete_retimed_windows(self):
        for p in (Program(("",)), Program(("0",))):
            m = 4*(base(clock(p).period, "")+1)
            for w in ("", "0", "1"):
                self.assertEqual(replay_empty_trial(p, w), [m] if not w else [])
