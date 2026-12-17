import itertools
import random
import unittest

from research.compass_queue.overview.compass_queue import encode
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_flag.duo.track_flag_duo import Reader, Small, address, stopped
from research.track_flag.walk.track_flag_walk import clock, date, offer, replay_empty_trial
from research.track_pair_read.overview.track_pair_read_serial import base


class DuoTest(unittest.TestCase):
    def test_all_pairs(self):
        for a, b in itertools.product(range(4), repeat=2):
            choices = [evolve(a | east << 2, 1) & 3 for east in range(4)]
            self.assertEqual(stopped(a, b), b not in choices)
        for x in range(64):
            self.assertNotEqual(tuple(evolve(x, t) & 3 for t in range(3)), (0, 2, 3))

    def test_opening_cone(self):
        for boundaries in itertools.product(range(4), repeat=2):
            image = 63
            for east, n in zip(boundaries, (6, 8)):
                old = east
                for j in reversed(range(n)):
                    old = old << 1 | ((image >> j & 1) ^ bool(old & 3))
                self.assertEqual(evolve(old, 1) & ((1 << n)-1), image)
                image = old
            self.assertTrue(stopped(old >> 1 & 3, evolve(old, 1) & 3))

    def test_counter(self):
        # Compare the finite transition to the existential report formula,
        # including input streams that no actual orbit can produce.
        rng = random.Random(5501)
        for _ in range(100):
            f = rng.choices(range(4), (7, 1, 1, 1), k=80)
            tags = [False]+[stopped(a, b) for a, b in zip(f, f[1:])]
            reader = Reader()
            for t, pair in enumerate(f):
                wanted = (f[t-1:t+1] == [2, 3] and
                          any(tags[s-3] and not any(f[s:t-1])
                              for s in range(3, t-5)))
                self.assertEqual(reader.read(pair), wanted)
                self.assertIn(reader.count, range(6))

    def test_small_control(self):
        # Exhaust the reachable product automaton on arbitrary pair streams.
        # The small reader may skip a report from an overlapping false opening,
        # but it cannot invent a report even on a physically impossible stream.
        initial = (None, 0, 0, 0)
        seen = {initial}
        todo = [initial]
        skipped = False
        while todo:
            old, recent, count, state = todo.pop()
            for pair in range(4):
                reader = Reader(old, recent, count)
                small = Small(state)
                full_hit = reader.read(pair)
                hit = small.read(pair)
                self.assertTrue(full_hit or not hit)
                skipped |= full_hit and not hit
                now = (reader.old, reader.recent, reader.count, small.state)
                if now not in seen:
                    seen.add(now)
                    todo.append(now)
        self.assertTrue(skipped)
        self.assertEqual({r[-1] for r in seen}, set(range(14)))

    def test_address(self):
        p = Program(("",))
        c = clock(p)
        self.assertEqual(address(p, 0), -10)
        for e in (0, 1, base(c.period, ""), base(c.period, "")+1, base(c.period, "1")):
            request = offer(c, e)
            t = date(c, e, request)
            f = t+4*(e+1)
            pauses = set(range(f+1, f+(8 if request else 9)))
            if request:
                pauses.add(t-3)
            self.assertEqual(len(pauses), 8)
            for i in (t-5, f-2, c.period << (16*(e+2))):
                seq = [address(p, j) for j in range(i-1, i+14)]
                for j, (x, y) in enumerate(zip(seq, seq[1:]), i):
                    self.assertEqual(y-x, int(j not in pauses))

    def test_ordinary_ticks(self):
        p = Program(("0",))
        _, samples = sample(encode(p, "1"), [(t, address(p, t), 2) for t in range(512)])
        reader = Reader()
        small = Small()
        for pair in samples:
            self.assertFalse(reader.read(int(pair[::-1], 2)))
            self.assertFalse(small.read(int(pair[::-1], 2)))
        self.assertEqual(reader.recent, 0)

    def test_full_trial_windows(self):
        for p in (Program(("",)), Program(("0",))):
            m = 4*(base(clock(p).period, "")+1)
            for w in ("", "0", "1"):
                for reader in (Reader, Small):
                    hits = replay_empty_trial(p, w, route=address, reader=reader, sites=2)
                    self.assertEqual(hits, [m+1] if not w else [])
