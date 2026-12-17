"""Two legal directions, first contacts, synchronized starts and literal replay."""
import unittest

from research.compass_queue.overview.compass_queue import encode, header
from research.forward.pulse import forward_pulse as m
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, Row, words


class ForwardPulse(unittest.TestCase):
    def read(self, p, word, n, **kwargs):
        row = encode(p, word)
        t = m.observe(row, len(p.rules), len(header(p)), n, **kwargs)
        m.validate(p, word, t)
        self.assertEqual(len(t.events), len(list(p.states(word, n-1))))
        for pair in (t.first, t.second):
            if pair:
                self.walk(pair)
        return t

    def walk(self, pair):
        """Rebuild every sample seen from the two-site trajectory."""
        log = {(t, x): bit for t, x, bit in pair.log}
        anchor = -2
        for c in pair.contacts:
            for t in range(c.start, c.arrival):
                self.assertEqual(log[t, anchor+t], 0)
            for t in range(c.arrival, c.hit):
                right = anchor+c.arrival-(t-c.arrival)
                self.assertEqual((log[t, right-1], log[t, right]), (0, 1))
            right = anchor+c.arrival-(c.hit-c.arrival)
            if c.hit+c.ray == right:
                self.assertEqual(log[c.hit, right], 0)
            else:
                self.assertEqual(c.hit+c.ray, right-1)
                self.assertEqual((log[c.hit, right-1], log[c.hit, right]), (1, 1))
            self.assertEqual(log[c.bell, c.bell+c.ray], c.bit)
            anchor = right-c.hit

    def test_changed_instruction(self):
        p = Program(("1", "0"))
        t = self.read(p, "1", 4)
        self.assertEqual(t.first.tick, 88320)
        self.assertEqual((len(t.first.log), len(t.second.log)), (55, 138))
        self.assertEqual([e.value for e in t.events], [1, 1, 0, None])
        self.assertEqual([e.reports(1) for e in t.events], [False, True, False, False])
        self.assertEqual(t.events[1].contacts[0].bell, 1243392)
        self.assertTrue(t.events[-1].reports(None))
        self.assertEqual(t.events[-1].close, 22542592)

    def test_same_clock(self):
        p = Program(("1",))
        x = self.read(p, "0", 1).events[0]
        y = self.read(p, "1", 1).events[0]
        self.assertEqual(x.clock, y.clock)
        self.assertEqual(x.contacts[0].start, y.contacts[0].start)
        self.assertEqual(x.contacts[-1].ray, y.contacts[-1].ray)
        self.assertEqual((x.contacts[0].bit, y.contacts[0].bit), (1, 0))
        self.assertEqual((x.value, y.value), (0, 1))

    def test_two_and_one(self):
        for rules in (("",), ("0",), ("1",), ("1", ""), ("", "1"), ("10",)):
            p = Program(rules)
            for word in words(2):
                x = self.read(p, word, 2)
                y = self.read(p, word, 2, one=True)
                self.assertIsNone(y.first)
                for a, b in zip(x.events, y.events, strict=True):
                    self.assertEqual((a.clock, a.value), (b.clock, b.value))
                    self.assertEqual(a.close-b.close, 64*a.clock.rear)
                    for c, d in zip(a.contacts, b.contacts, strict=True):
                        self.assertEqual((c.ray, c.bit), (d.ray, d.bit))

    def test_no_tick_between_arrival_and_contact(self):
        t = self.read(Program(("",)), "10", 3)
        c = t.events[1].contacts[0]
        self.assertEqual(c.arrival, c.hit)
        self.assertEqual(c.ray, -25)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for independent replay")
    def test_direct(self):
        p = Program(("1",))
        x = self.read(p, "1", 2, reduce=False)
        y = self.read(p, "1", 2)
        self.assertEqual(x.first.log, y.first.log)
        self.assertEqual(x.second.log, y.second.log)
        self.assertEqual(x.events, y.events)
        m.verify(p, "1", x)

    def test_validation(self):
        for shape in ((0, 1, 1), (1, 0, 1), (1, 1, 0), (2, 3, 1)):
            with self.assertRaises(ValueError):
                m.observe(Row(""), *shape)
        with self.assertRaises(ValueError):
            m.Pair(Row("0"), 1, -2, True).window(1)
