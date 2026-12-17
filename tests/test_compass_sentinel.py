from itertools import product
from unittest import TestCase

from research.compass_bell.overview.compass_bell import Target
from research.compass.seal.compass_seal import Entry, check, replay, serial
from research.compass.sentinel.compass_sentinel import alarm, command, compare, encode, flag, load, target
from research.general.rule30.rule30 import Program, words


def source_trace(p, word, n):
    """Check complete half-open segments, including sentinel rotations."""
    q = target(p)
    stream = q.program.states(load(p, word), (q.size+2)*n+1)
    left, right = word, ""
    for phase, tape in p.program.states(word, n-1):
        assert tape == left+right
        if not left:
            for i in range(q.size):
                k, w = next(stream)
                assert k == (2*phase+i) % q.size
                assert w and not (k == q.mark and w[0] == "1")
            left, right = right, ""
        if left:
            k, w = next(stream)
            assert (k, w) == (2*phase, encode(left)+flag(p)+encode(right))
            assert (k == q.mark and w[0] == "1") == (phase == p.mark and tape[0] == "1")
            k1, w1 = next(stream)
            assert k1 == k+1 and w1.startswith("0")
            if left[0] == "1":
                right += p.program.rules[phase]
            left = left[1:]
        else:
            for _ in range(q.size):
                k, w = next(stream)
                assert w and not (k == q.mark and w[0] == "1")


class TestSentinel(TestCase):
    def test_all_segments(self):
        for size in (1, 2, 3):
            for rules in product(words(1), repeat=size):
                for mark, word in product(range(size), words(2)):
                    source_trace(Target(Program(rules), mark), word, 20)
        for m in (1, 4, 13):
            p = Target(Program(("110",)*m), m-1)
            source_trace(p, "101", 64)

    def test_no_sensing(self):
        for p in (Target(Program(("",)), 0), Target(Program(("1", "11")), 1)):
            q = target(p)
            for w in words(1):
                z = load(p, w)
                for u, v in product(words(4), words(6)):
                    self.assertEqual(compare(q, z, u, v), check(q, z, u, v))

    def test_infinite_silent_sentinel(self):
        p = Target(Program(("11",)), 0)
        self.assertTrue(compare(p, "", "1", "1"))
        self.assertFalse(check(p, "", "1", "1"))
        q = target(p)
        for k, w in q.program.states(load(p, ""), 254):
            self.assertTrue(w)
            self.assertFalse(k == q.mark and w[0] == "1")

    def test_complete_rows(self):
        for p in (Target(Program(("1", "", "", "")), 1),
                  Target(Program(("011", "110", "11")), 2)):
            q = target(p)
            for w in ("", "1", "010"):
                z = load(p, w)
                s = serial(q, "", z)
                u, events, dates = "", [], []
                for k, v in q.program.states(z, 40):
                    dates.append(32*(serial(q, u, v)-s)+1)
                    events.append(Entry(q, z, u, v, k == q.mark and v[0] == "1"))
                    u += v[0]
                _, rows = replay(q, z, dates)
                self.assertEqual([command(row) for row in rows], events)
                self.assertEqual([alarm(row) for row in rows], [e.pulse for e in events])
                _, stray = replay(q, z, [t+32 for t in dates])
                self.assertFalse(any(map(alarm, stray)))
