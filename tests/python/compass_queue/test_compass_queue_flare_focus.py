"""Selected first-pass launches, ordinary orbits and independent edits."""

from itertools import product
from unittest import TestCase

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_focus.compass_queue_flare_focus import (
    APPEND, NEAR, PROGRAM, _inverse, encode, layout, raw_origin, replay, schedule,
    selected, tape, tap, upper,
)
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


def words(n):
    for k in range(n+1):
        for v in product("01", repeat=k):
            yield "".join(v)


class TestQueueFlareFocus(TestCase):
    def test_inverse(self):
        for k in range(23):
            for state in range(4):
                for raw in (0, 0x880115, 0xFA017, (1 << k)-1):
                    x = raw & ((1 << k)-1)
                    y = evolve(x | (state << k), 1)
                    self.assertEqual(_inverse(y & ((1 << k)-1), k, state), x)

    def test_raw_clock(self):
        for program in (APPEND, PROGRAM, Program(("", "")), Program(("01", "0"))):
            q = raw_origin(program)
            self.assertEqual(q.period, 1 << max(1, sum(map(len, program.rules))))
            for k in range(8):
                i = tap(q, k)
                if k:
                    self.assertLess(i, tap(q, k-1))
                y = upper(q, k, 0)
                self.assertEqual(evolve(y, q.period << k) ^ y, 1)
                self.assertEqual(upper(q, k, 3), upper(q, k, 3+(2 << k)))

    def test_first_generation(self):
        for program in (APPEND, PROGRAM, Program(("",)), Program(("11", "010"))):
            for w in words(6):
                for i, (_, v) in enumerate(program.states(w, len(w))):
                    s = schedule(program, w[:i], len(w)-i)
                    self.assertEqual((s.address, w[i:]+s.writes), (3*i, v))
                    self.assertEqual(s.strobes+launch(0, w), launch(3*i, v))

    def test_every_short(self):
        for w in words(3):
            r = replay(PROGRAM, w[:1], w[1:], origin=NEAR)
            mark = next((i for i, (p, v) in enumerate(PROGRAM.states(w, 24))
                         if p == 1 and v.startswith("1")), None)
            self.assertEqual(bool(r.first_alarm), mark is not None)
            if mark:
                self.assertEqual(r.first_alarm, 733 if w[0] == "1" else 1569)

    def test_miss(self):
        r = replay(PROGRAM, "1", "010", origin=NEAR)
        self.assertIsNone(r.first_alarm)
        self.assertEqual(list(PROGRAM.states("1010", 5))[-1], (1, "101"))

    def test_generated(self):
        for b in (0, 1):
            for edit in (False, True):
                r = replay(APPEND, str(b), "", diagnostic=edit)
                self.assertEqual(r.promoted_tape, "1" if b else "")
                self.assertEqual(r.opening, 98 if b else 6)
                self.assertEqual(r.first_alarm,
                                 (20797 if b else 1569) if b ^ edit else None)

    def test_generic_origin(self):
        for p in (Program(("", "")), Program(("1", "01")), Program(("01", "0"))):
            for prefix, suffix in (("", "1"), ("0", "01"), ("0", "10")):
                r = replay(p, prefix, suffix)
                self.assertEqual(bool(r.first_alarm), suffix.startswith("1"))
        for w in ("01", "11", "00"):
            self.assertEqual(selected(PROGRAM, w, 1, 1), encode(PROGRAM, w[:1], w[1:]))
            self.assertEqual(selected(PROGRAM, w, 1, 0), encode(PROGRAM, "", ""))
            self.assertEqual(selected(PROGRAM, w, 3, 3), encode(PROGRAM, "", ""))

    def test_shared_schedule(self):
        for p, q, u in ((PROGRAM, NEAR, "0"), (PROGRAM, NEAR, "1"),
                        (Program(("",)), None, "01")):
            g, h = [layout(p, u, b+"01", q) for b in "01"]
            self.assertEqual((g.plan, g.ray, g.polarity, g.width),
                             (h.plan, h.ray, h.polarity, h.width))
            self.assertEqual(g.top ^ h.top, 1)
            t, a = g.plan.opening, g.plan.pin
            windows = [(t, -134, a+256)]
            x, y = [sample(encode(p, u, b+"01", q), windows)[1][0] for b in "01"]
            self.assertEqual([i-134 for i, (l, r) in enumerate(zip(x, y)) if l != r], [a])

    def test_last_and_full(self):
        for m in (0, 1, 4, 32):
            stem = tape(m, 1)
            common = schedule(PROGRAM, stem, 1, NEAR)
            self.assertEqual(common.writes, "1"+"0101"*(m+1))
            for b in (0, 1):
                u = tape(m, b)
                full = schedule(PROGRAM, u, 0, NEAR)
                self.assertEqual(full.writes, "1"*b+"0101"*(m+1))
                for word, plan in ((u, full), (stem+str(b), common)):
                    states = list(PROGRAM.states(word, len(u)+12))
                    p, w = states[len(u)]
                    self.assertEqual((p, int(w[0])), (1, b))
                    self.assertEqual(launch(plan.address, w)-launch(0, word), plan.strobes)
                    self.assertFalse(any(i == 1 and v.startswith("1")
                                         for i, v in states[:len(u)]))
                    if not b:
                        self.assertEqual(states[len(u):len(u)+9], states[len(u)+4:])
