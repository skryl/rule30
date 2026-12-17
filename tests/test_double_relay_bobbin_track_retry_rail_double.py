"""Two chronological raw contacts from the very first command."""

from itertools import islice, product
from unittest import TestCase
from unittest.mock import patch

from research.compass_queue.overview.compass_queue import encode, launch
from research.double_relay_bobbin_track.retry_rail.double_relay_bobbin_track_retry_rail import Observer, decode, emission
from research.double_relay_bobbin_track.retry_rail_double.double_relay_bobbin_track_retry_rail_double import replay, simple, visits
from research.double_relay_bobbin_track.retry_west.double_relay_bobbin_track_retry_west import moving
from research.general.rule30.rule30 import Program


class Double(TestCase):
    def check(self, p, w, length, choices=simple):
        x = encode(p, w)
        obs = Observer(p)
        q = obs.q
        with patch.object(Program, "states", side_effect=AssertionError):
            got = replay(p, x, length, choices)
        actual = list(p.states(w, length))
        raw = []
        last = -1
        for n, visit in enumerate(got):
            tape = actual[n][1] if n < len(actual) else ""
            self.assertEqual(visit.answer, tape[:1] or None)
            self.assertEqual(visit.width, None if n < len(w) else len(w))
            a, b = visit.hits
            self.assertLess(last, a.tick)
            self.assertLess(a.tick, b.tick)
            self.assertLess(b.tick, visit.deadline)
            self.assertEqual((a.rank, b.rank), (3*n+1, 3*n+2))
            if n >= len(w):
                self.assertEqual(decode(a.bit, b.bit), visit.answer)
                self.assertEqual(visit.nominal, q.P*(launch(3*n, tape)-launch(0, w)))
            for h in visit.hits:
                self.assertEqual(h.site, obs.site(h.tick))
                k = q.distance(h.rank)
                self.assertEqual(h.tick-h.site, k)
                raw.append((h.tick, h.site, h.rank, h.bit))
                if n > len(w) or n == len(w) and (h is a or a.bit):
                    t = visit.nominal+(q.P << (3*n))*(1 if h is a else 3)
                    self.assertGreater(h.tick, t)
                    value, = moving(x, [(t, t-k, 1)], None)
                    self.assertEqual(str(h.bit), value)
            last = visit.deadline-1

        stream = iter(raw)
        def measure(t, site, rank):
            tick, cell, i, value = next(stream)
            self.assertEqual((tick, cell, i), (t, site, rank))
            return value
        self.assertEqual(list(islice(visits(obs, measure, choices), length)), got)
        self.assertEqual(list(stream), [])
        return got

    def test_original_and_generated(self):
        for rules in (("",), ("0",), ("1",), ("", "1")):
            for width in range(3):
                for bits in product("01", repeat=width):
                    self.check(Program(rules), "".join(bits), 3)
        self.check(Program(("",)*8), "", 2)

    def test_raw_reuse(self):
        for rule, raw, answer in (("", (1, 1), None), ("0", (1, 0), "0"), ("1", (0, 1), "1")):
            v = self.check(Program((rule,)), "1", 2)[1]
            self.assertEqual(tuple(h.bit for h in v.hits), raw)
            self.assertEqual(v.answer, answer)

    def test_remaining_original(self):
        # The raw pair is ambiguous before the width is identified.
        first = self.check(Program(("1",)), "10", 3)
        self.assertNotEqual(decode(*(h.bit for h in first[1].hits)), first[1].answer)
        self.assertEqual([v.answer for v in first], ["1", "0", "1"])

    def test_independent_retries(self):
        p = Program(("1",))
        obs = Observer(p)
        def last(n, channel):
            k = obs.q.distance(3*n+(1 if channel == "head" else 2))
            return obs.count(k)-(n % 2 if channel == "head" else 0)
        a = self.check(p, "11", 4, last)
        b = self.check(p, "11", 4)
        self.assertEqual([v.answer for v in a], ["1"]*4)
        self.assertEqual([[h.bit for h in v.hits] for v in a],
                         [[h.bit for h in v.hits] for v in b])
        self.assertTrue(all(x.hits[-1].tick > y.hits[-1].tick for x,y in zip(a,b)))

    def test_intervention(self):
        for rule, channel in (("0", "late"), ("1", "head")):
            p = Program((rule,))
            original = self.check(p, "1", 3)
            flip = emission(Observer(p), original[-1], channel)
            edited = replay(p, encode(p, "1"), 3, flip=flip)
            self.assertEqual(edited[:2], original[:2])
            self.assertNotEqual(edited[2].answer, original[2].answer)
            if channel == "late":
                self.assertEqual(flip, (15936, 15899))
                self.assertEqual(original[2].hits[1].tick, 2**117+15936)
                self.assertEqual(edited[2].answer, "0")

    def test_calendar(self):
        # Both appointment phases are determined before the first hit.
        obs = Observer(Program(("0",)))
        actions = []
        def choose(n, channel):
            actions.append(channel)
            return 0
        def measure(t, site, rank):
            actions.append(rank)
            return 0
        next(visits(obs, measure, choose))
        self.assertEqual(actions, ["head", "late", 1, 2])
        with self.assertRaises(ValueError):
            next(visits(obs, measure, lambda n,c: -1))
        with self.assertRaises(ValueError):
            next(visits(obs, lambda t,s,r: 2))
