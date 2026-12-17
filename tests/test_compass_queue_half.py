from itertools import islice
from unittest import TestCase

from research.compass_queue.half.compass_queue_half import (
    Spot, arithmetic, check, depth, dial, physical, race, replay, source,
)


class TestCompassQueueHalf(TestCase):
    def test_source(self):
        self.assertEqual([source(n) for n in range(13)],
                         [None, None, None, 18, None, 30, 54, 42, None, 54, 90, 66, 126])
        self.assertEqual(check(64), 57)

    def test_streams(self):
        for n in range(20):
            for on_ring, take in ((True, dial), (False, depth)):
                records = arithmetic("1000"*n, on_ring)
                spots = list(islice(take(records), n+1))
                self.assertEqual([z.lit for z in spots], [True]*n+[False])
                self.assertEqual(sorted({z.time for z in spots}), [z.time for z in spots])

    def test_rendezvous_only(self):
        # Both timing models must work without extra data after the end.
        for n in range(301):
            for when in (lambda i: i, lambda i: 17+3**i):
                spots = (Spot(when(i), i < n) for i in range(n+1))
                self.assertEqual(race(spots), n > 0 and n.bit_count() > 1)

    def test_short_replay(self):
        self.assertEqual(replay(0, True, "python")[1:], (False, [(0, 1)]))
        self.assertEqual(replay(0, False, "python")[1:],
                         (False, [(i, None) for i in (0, 1, 3, 7, 15)]))

    def test_guardrails(self):
        for action in (lambda: source(-1), lambda: check(-1), lambda: replay(-1, False),
                       lambda: replay(0, True, width=1),
                       lambda: next(physical(0, 32, 1, {}, 0, True))):
            with self.assertRaises(ValueError):
                action()
