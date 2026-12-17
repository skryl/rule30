import itertools
import os
import unittest

from research.double_relay_bobbin_track.switchback_fork.double_relay_bobbin_track_switchback_fork import (
    BLOCK, COST, DISTANCE, DUE, HOLD, INITIAL, LENGTH, SITES, START,
    anchors, check, decode, replay, seed,
)


class ForkTests(unittest.TestCase):
    def test_finite_actions(self):
        check()
        self.assertEqual(COST[HOLD], 20541)
        self.assertEqual(SITES[1]-SITES[0], 22)
        self.assertEqual(DUE[1]-DUE[0], 22)
        margins = [DUE[i]-START[i]-DISTANCE[i]-(LENGTH-1) for i in (0, 1)]
        self.assertEqual(margins, [4122, 47099])

    def test_listener(self):
        for waits in ((0,)*8, range(8), (12, 0, 6, 0, 3, 10, 0, 9012)):
            bases = tuple(anchors(waits))
            for answers in itertools.product(range(2), repeat=len(bases)):
                events = []
                expect = []
                for a, b in zip(bases, answers):
                    t = a+START[b]
                    events.extend((t, t+DISTANCE[b]))
                    expect.append((t, b, a+DUE[b], SITES[b]))
                self.assertEqual(decode(events), tuple(expect))
                self.assertEqual(decode(events[1:]), tuple(expect[1:]))
                for i in range(1, len(bases)):
                    dt = expect[i][2]-expect[i-1][2]
                    self.assertEqual(dt, BLOCK+41082*waits[i]+22*(answers[i]-answers[i-1]))

    def test_invalid_waits(self):
        self.assertEqual(tuple(anchors((0, 1, 2))), (INITIAL, 193612, 399975))
        for value in (-1, 1.1):
            with self.assertRaises(ValueError):
                tuple(anchors((0, value)))

    @unittest.skipUnless(os.environ.get("TRACK_FORK_FULL"), "long raw cones")
    def test_four_physical_answers(self):
        for b, u in enumerate((227, 233)):
            tick = INITIAL+DUE[b]
            normal = replay(b)
            flipped = replay(b, edits=((tick, SITES[b]),))
            word = "0"*(u-225)+"1"
            natural = replay(b, east=word)
            seed0 = seed((0, 1), b)
            seed1 = seed((0, 1), b, east=word)
            self.assertEqual(seed1.start, seed0.start)
            self.assertEqual(seed1.data, seed0.data+word)
            self.assertEqual(seed1[u]-seed0[u], 1)
            self.assertTrue(seed0.data.endswith(seed((0,), b).data))
            self.assertEqual(normal.contacts[:2], ((0, 224, b), (tick, SITES[b], 1)))
            self.assertEqual(flipped.contacts[:2], ((0, 224, b), (tick, SITES[b], 0)))
            self.assertEqual(natural.contacts[:2], flipped.contacts[:2])
            self.assertEqual(natural.hits, flipped.hits)
            self.assertEqual(normal.hits[:2], flipped.hits[:2])
            self.assertEqual(normal.hits[2:], (214684, 235638))
            self.assertEqual(natural.hits[2:], (256471, 278593))
            self.assertEqual(normal.contacts[2][:2], (289480, 224))
            self.assertEqual(natural.contacts[2][:2], (289458, 202))
            self.assertEqual(natural.through, 310184)

    @unittest.skipUnless(os.environ.get("TRACK_FORK_FULL"), "long raw cones")
    def test_successive_edits(self):
        trace = replay(1, (0, 1, 2), edits=((124199, 224), (289458, 202)))
        self.assertEqual(trace.contacts[:3], ((0, 224, 1), (124199, 224, 0), (289458, 202, 0)))
        self.assertEqual(trace.contacts[3][:2], (495821, 202))
        self.assertEqual(trace.hits[-2:], (462834, 484956))


if __name__ == "__main__":
    unittest.main()
