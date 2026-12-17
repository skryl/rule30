import random
import unittest

from research.compass_growth.counter_race_relay.compass_growth_counter_race_relay import (
    CREDIT, DOWN, EVEN, MORE_X, MORE_Y, STOP, TABLE, Watch, encode, fly,
    observe, replay, station,
)
from research.forward_loom.weave.forward_loom_weave import step
from research.two_ray.overview.two_ray import State, validate


class TestRelay(unittest.TestCase):
    def test_padded_family(self):
        validate(TABLE, State(DOWN, 0, 0))
        rows = [encode(y, 10) for y in range(22)]
        self.assertEqual(len({r.release for r in rows}), 1)
        self.assertEqual(len({r.report for r in rows}), 1)
        self.assertEqual(len({r.port for r in rows}), 11)
        for y, row in enumerate(rows):
            flight = fly(row)
            self.assertEqual([flight.pins[11*i] & 1 for i in range(y+1)], [0]*y+[1])
            self.assertTrue(all(flight.pins[11*i+1] & 2 for i in range(y)))
            self.assertEqual(flight.bit, 1-(y & 1))
            out = replay(y, 10)
            self.assertIn((22*y+2, MORE_Y if y % 2 else STOP),
                          [(e.tick, e.watch.pc) for e in out.events])

    def test_single_site(self):
        for y in (0, 2, 14, 52, 118):
            short, long = encode(y), encode(y+1)
            x, z = short.row, long.row
            for _ in range(short.launch):
                x, z = step(x), step(z)
            self.assertEqual(x ^ z, 1 << short.ray)
            a = replay(y, flip=True)
            b = replay(y+1)
            self.assertEqual(a.events, b.events)
            self.assertEqual(a.meets, b.meets)
            self.assertEqual(replay(y+1, flip=True).events, replay(y).events)
            at = next(e for e in a.events if e.tick == short.launch)
            control = next(e for e in replay(y).events if e.tick == short.launch)
            self.assertEqual(at.watch, control.watch)
            self.assertEqual((at.watch.pc, at.next_pc, control.next_pc), (DOWN, CREDIT, EVEN))

    def test_ongoing(self):
        out = replay(15, legs=18)
        self.assertEqual(len(out.meets), 19)
        self.assertEqual([x for _, x in out.meets], [5*q for q in range(15, 34)])
        self.assertEqual([e.watch.pc for e in out.events if e.watch.pc in (MORE_X, MORE_Y)],
                         [MORE_Y, MORE_X]*9+[MORE_Y])
        self.assertEqual(station(Watch(CREDIT), 0).pc, CREDIT)
        self.assertEqual(station(Watch(CREDIT), 2).pc, DOWN)

    def test_suffix_replacements(self):
        rng = random.Random(908)
        for y in (0, 1, 24, 25):
            for flip in (False, True):
                layout = encode(y, 16)
                flight = fly(layout, flip, east=lambda _: rng.getrandbits(91))
                self.assertEqual(flight.bit, 1-((y ^ flip) & 1))

    def test_full_stationary_trace(self):
        # Direct evolution of every ray in the 65-site detector's
        # observation cone, including the earlier six flight ticks.
        layout = encode(0, full=True)
        self.assertEqual(fly(layout).reports, (82478,))
        self.assertEqual(fly(layout, flip=True, east=lambda i: 7919*i).reports, ())

    def test_invalid(self):
        with self.assertRaises(ValueError):
            encode(-1)
        with self.assertRaises(ValueError):
            encode(8, 3)
        with self.assertRaises(ValueError):
            observe(fly(encode(2)), -1)
        with self.assertRaises(ValueError):
            fly(encode(0), east=lambda _: -1)


if __name__ == "__main__":
    unittest.main()
