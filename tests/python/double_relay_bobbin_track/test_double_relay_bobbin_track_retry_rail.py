"""One prescribed moving trajectory, direct raw head decisions."""

from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.compass_queue.overview.compass_queue import encode, launch
from research.double_relay_bobbin_track.retry_rail.double_relay_bobbin_track_retry_rail import Observer, Orbit, default, emission, replay, visits
from research.double_relay_bobbin_track.retry_west.double_relay_bobbin_track_retry_west import moving
from research.general.rule30.rule30 import Program


class Rail(TestCase):
    def check(self, p, w, length, choices=default):
        x = encode(p, w)
        obs = Observer(p)
        q = obs.q
        with patch.object(Program, "states", side_effect=AssertionError):
            got = replay(p, x, length, choices)
        actual = list(p.states(w, length))
        prior = -1
        raw = {}
        for i, visit in enumerate(got):
            tape = actual[i][1] if i < len(actual) else ""
            self.assertEqual(visit.answer, tape[:1] or None)
            self.assertEqual(visit.width, None if i < len(w) else len(w))
            self.assertEqual(len(visit.hits), 4 if i <= len(w) else 2)
            for h in visit.hits:
                self.assertEqual(h.site, obs.site(h.tick))
                self.assertGreater(h.tick, prior)
                self.assertLess(h.tick, visit.deadline)
                self.assertEqual(q.distance(h.rank), h.tick-h.site)
                prior = h.tick
                raw[h.tick] = h.bit
                if i >= len(w) and h.final:
                    nominal = q.P*(launch(3*i, tape)-launch(0, w))
                    self.assertEqual(visit.nominal, nominal)
                    t = nominal+(q.P << (3*i))*(1 if h.channel == "head" else 3)
                    self.assertGreater(h.tick, t)
                    direct = moving(x, [(t, t-q.distance(h.rank), 1)], None)
                    self.assertEqual(direct[0], str(h.bit))
            prior = visit.deadline-1
        # The observer needs the time-ordered raw bits only. No patch access.
        feed = visits(obs, lambda t, c, i: raw[t], choices)
        self.assertEqual([next(feed) for _ in got], got)
        return x, obs, got

    def test_unknown_width(self):
        for rules in (("",), ("0",), ("1",)):
            for width in range(3):
                for bits in product("01", repeat=width):
                    self.check(Program(rules), "".join(bits), 3)

    def test_post_write(self):
        _, _, v = self.check(Program(("0",)), "1", 3)
        self.assertEqual([h.answer for h in v], ["1", "0", None])
        self.assertEqual([h.bit for h in v[1].hits], [1, 1, 1, 0])
        self.assertEqual([h.bit for h in v[2].hits], [1, 1])
        self.assertEqual(v[2].hits[-1].tick, 2**117+2**43+15936)

    def test_arbitrary_retries(self):
        p = Program(("1",))
        obs = Observer(p)
        def very_late(n, final, channel):
            k = obs.q.distance(3*n+(1 if channel == "head" else 2))
            return obs.count(k)-int(not final)
        _, _, v = self.check(p, "11", 4, very_late)
        self.assertEqual([r.answer for r in v], ["1"]*4)

    def test_hold_schedule(self):
        obs = Observer(Program(("", "1")))
        for k in range(1, 35):
            t = obs.block(k)
            self.assertEqual(t, 1 << (8+3*k))
            self.assertEqual(obs.site(t-1), obs.site(t))
            self.assertEqual(obs.site(t+1), obs.site(t)+1)
            self.assertEqual(obs.site(t-2), obs.site(t)-1)

    def test_receives_and_changes(self):
        for rule, channel in (("0", "late"), ("1", "head")):
            p = Program((rule,))
            x, obs, original = self.check(p, "1", 3)
            flip = emission(obs, original[-1], channel)
            edited = replay(p, x, 3, flip=flip)
            self.assertEqual(edited[:2], original[:2])
            before = next(h for h in original[-1].hits if h.channel == channel)
            after = next(h for h in edited[-1].hits if h.channel == channel)
            self.assertNotEqual(before.bit, after.bit)
            self.assertNotEqual(edited[-1].answer, original[-1].answer)
            if rule == "0":
                self.assertEqual(flip, (15936, 15899))
                self.assertEqual(edited[-1].answer, "0")
            i = before.rank
            k = obs.q.distance(i)
            period = obs.q.P << (i+1)
            old = Orbit(x, obs)
            new = Orbit(x, obs, flip)
            for t in (obs.block(k), obs.block(k)+1, before.tick, obs.block(k+1)-1):
                self.assertEqual(obs.site(t), t-k)
                self.assertEqual(old.at(t,t-k,i) ^ new.at(t,t-k,i), 1)
                # Verify independently by direct clipped evolution for the
                # reduced phase and for one further complete cycle.
                for tick in (t % period, t % period+period):
                    b, = moving(x, [(tick, tick-k, 1)], None)
                    self.assertEqual(b, str(old.at(t,t-k,i)))

    def test_eight_and_mixed(self):
        self.check(Program(("",)*8), "", 2)
        self.check(Program(("", "1")), "01", 3)

    def test_bad_schedule(self):
        p = Program(("1",))
        x = encode(p, "1")
        for plan in (lambda n,b,c: 1, lambda n,b,c: (1 << 300) if b else 0):
            with self.assertRaises(ValueError):
                replay(p, x, 1, plan)
