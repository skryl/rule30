from itertools import islice
import unittest
from unittest.mock import patch

from research.two_ray.overview.two_ray import State, advance
from research.two_ray.overview.two_ray_columns import Orbit
from research.two_ray.short.two_ray_short import encode, install, replay
from research.two_ray.reply.two_ray_reply import observe, post_test, recover, respond


class Reply(unittest.TestCase):
    @staticmethod
    def start(table, state):
        return Orbit(int(install(encode(table, state)).data, 2))

    def test_invert_real_row(self):
        # Supply the responder with a materialized 14-tick row and no
        # access to either the previous row or the old program.
        for axis in ("X", "Y"):
            table = (("dec"+axis, 0, 1), ("halt",))
            start = State(0, 1, 1)
            orbit = self.start(table, start)
            mask = (2 << (orbit.width+28))-1
            bits = advance(orbit.seed, 14, mask)
            for flip in (0, 1):
                z = Orbit(bits ^ (flip << 9))
                with patch.object(State, "step", side_effect=AssertionError):
                    p, c, v, d = respond(z)
                self.assertEqual((p, c, v), (table, start, flip))
                self.assertGreater(d, 0)
                self.assertEqual(recover(z).width, orbit.width)
                prior = recover(z)
                restored = sum(prior.source(j) << j for j in range(orbit.width+1))
                self.assertEqual(restored, orbit.seed)
                lazy = post_test(orbit, 0, bool(flip))
                # Compare every physical position on the short answer row.
                for j in range(lazy.width+1):
                    self.assertEqual(lazy.source(j), (z.seed >> j) & 1)

    def test_same_ordinary_dates(self):
        table = (("decX", 0, 1), ("halt",))
        start = State(0, 1, 1)
        events = [(t, c, b) for t, p, c, b in observe(self.start(table, start)) if p == table]
        self.assertEqual(events, list(replay(table, start, 3)))

    def test_delayed_halt(self):
        table = (("decX", 1, 0), ("halt",))
        orbit = self.start(table, State(0, 0, 0))
        unedited = list(islice(observe(orbit), 4))
        self.assertEqual([t for t, _, _, _ in unedited], [k << 21 for k in range(4)])
        self.assertEqual([z for _, _, _, z in unedited], [1]*4)
        changed = list(observe(orbit, [2]))
        self.assertEqual(changed[:2], unedited[:2])
        self.assertEqual(changed[2][:-1], unedited[2][:-1])
        self.assertEqual(changed[2][-1], 0)
        self.assertEqual(changed[3], (4397240, table, State(1, 0, 0), None))

    def test_suppress_and_restore(self):
        table = (("decX", 1, 0), ("halt",))
        orbit = self.start(table, State(0, 1, 0))
        self.assertEqual(list(observe(orbit))[-1], (1393726, table, State(1, 0, 0), None))
        silent = list(islice(observe(orbit, [0]), 5))
        self.assertTrue(all(s == State(0, 0, 0) and v == 1 for _, _, s, v in silent[1:]))
        resumed = list(observe(orbit, [0, 3]))
        self.assertEqual(resumed[:3], silent[:3])
        self.assertEqual(resumed[-1][2:], (State(1, 0, 0), None))
