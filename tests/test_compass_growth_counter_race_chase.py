import unittest
from itertools import islice

from research.compass_growth.counter_race_chase.compass_growth_counter_race_chase import (
    Pair, Point, Watch, command, decode, meeting, observe, replay, route, taps, tick, walk,
)
from research.compass_growth.counter_race_store.compass_growth_counter_race_store import frames
from research.compass_growth.counter_race_sum.compass_growth_counter_race_sum import encode, replay as suffix_replay


class TestChase(unittest.TestCase):
    def test_local_commands(self):
        away = Pair(Point(7, "outward"), Point(9, "pursuing"))
        for action in ("credit", "start", "reset"):
            self.assertEqual(command(away, action), away)
        mixed = Pair(Point(3, "home"), Point(0, "home"))
        self.assertEqual(command(mixed, "reset"), Pair(mixed.scout, Point()))
        watch = Watch(("down", 12), 0, 1, away)
        self.assertEqual(tick(0, watch, 0), tick(0, watch, 15))
        self.assertEqual(route(0, ("carry",), 0, 4, True).action, "credit")
        self.assertEqual(route(0, ("carry",), 0, 0, True).action, "none")

    def test_meetings(self):
        for q in (1, 2, 3, 13, 119):
            team = command(Pair(), "credit")
            for _ in range(153+143*q):
                self.assertEqual(command(team, "credit"), team)
                team = walk(team)
            team = command(team, "start")
            for i in range(143*q):
                self.assertEqual(meeting(team), i == 65*q)
                self.assertNotEqual(team.scout.place, 0)
                if meeting(team):
                    self.assertEqual(team.scout.place, 65*q)
                nxt = walk(team)
                for a, b in zip(team, nxt):
                    self.assertLessEqual(abs(a.place-b.place), 1)
                team = nxt
            self.assertEqual((team.scout.place, team.courier.place), (0, 0))
            self.assertEqual(command(team, "reset"), Pair())

    def test_exact_lead(self):
        for p, x, y, lead in ((0, 0, 13, 8), (3, 2, 0, 22), (3, 7, 19, 33)):
            out = replay(p, x, y)
            self.assertEqual(out.pc, ("stop",))
            self.assertEqual(out.first, out.tick+lead)

    def test_replacement(self):
        for p, x, y in ((2, 0, 0), (0, 1, 2), (0, 0, 0), (1, 1, 1),
                        (0, 0, 13), (1, 1, 15), (0, 0, 67), (0, 0, 123)):
            out = replay(p, x, y)
            ref = suffix_replay(p, x, y)
            self.assertEqual((out.pc, out.tick, out.first), (ref.pc, ref.tick, ref.first))
            self.assertEqual(len(out.events), len(ref.events))
            for e, f in zip(out.events, ref.events):
                self.assertEqual((e.tick, e.pc, e.pins, e.order.pc, e.order.delay),
                                 (f.tick, f.pc, f.pins, f.next_pc, f.delay))
                if f.read is not None:
                    self.assertEqual(e.team.scout.place != 0, f.read.debit)

    def test_reuse(self):
        result = replay(0, 0, 1575)
        self.assertEqual(result.meets, ((25900, 7865), (37639, 585)))
        self.assertEqual((result.pc, result.tick, result.first), (("bonus",), 38914, None))
        self.assertEqual(len(result.events), 2106)
        self.assertEqual(replay(0, 0, 123, full=True), replay(0, 0, 123))

    def test_single_write(self):
        # A real one-site intervention in the Rule 30 evolution. The
        # intervening source labels coincide until the first X debit.
        row = encode(0, 0, 15)
        out = decode(0, row)
        credit = next(e for e in out.events if e.pc == ("carry",))
        self.assertEqual(credit.tick, 579)
        altered = list(islice(frames(row, flip=credit.tick), 877))
        changed = observe(0, map(taps, altered))
        self.assertEqual(changed.events[-1].tick, 875)
        self.assertEqual(changed.events[-1].pc, ("boot", 2))
        n = len(changed.events)
        self.assertEqual([(e.tick, e.pc) for e in changed.events],
                         [(e.tick, e.pc) for e in out.events[:n]])
        self.assertEqual(out.events[n-1].order.pc, ("give", 2, 0))
        self.assertEqual(changed.events[-1].order.pc, ("bonus",))
        # Off the valid image, the physical detector can disagree.
        self.assertEqual(next(t for t, b in enumerate(altered) if b & 15 == 12), 763)
        self.assertEqual(out.first, 1214)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            observe(-1, ())
        with self.assertRaises(ValueError):
            observe(0, [0]*288)
        with self.assertRaises(ValueError):
            command(Pair(), "unknown")
