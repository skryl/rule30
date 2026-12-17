"""Direct delay arithmetic, same-clock witnesses and independent replays."""
from dataclasses import replace
import unittest

from research.compass_queue.overview.compass_queue import encode, header
from research.forward.delay import forward_delay as m
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, Row, words


class ForwardDelay(unittest.TestCase):
    def read(self, p, word, n, reduce=True):
        row = encode(p, word)
        sensor, events = m.observe(row, len(p.rules), len(header(p)), n, reduce)
        list(m.validate(p, word, events))
        self.assertEqual(len(events), len(list(p.states(word, n-1))))
        last_t = 0
        last_x = len(header(p))+1
        for t, x, _ in sensor.log:
            self.assertLess(last_t, t)
            self.assertLessEqual(0, x-last_x)
            self.assertLessEqual(x-last_x, t-last_t)
            self.assertLessEqual(t-last_t-(x-last_x), 1)
            last_t, last_x = t, x
        return sensor, events

    def test_same_clock(self):
        p = Program(("1",))
        a, u = self.read(p, "0", 1)
        b, v = self.read(p, "1", 1)
        self.assertEqual(u[0].clock, v[0].clock)
        self.assertEqual([(t, x) for t, x, _ in a.log], [(t, x) for t, x, _ in b.log])
        self.assertEqual((u[0].value, v[0].value), (0, 1))
        self.assertEqual((u[0].pair[0], v[0].pair[0]), (1, 0))

    def test_later_choice(self):
        p = Program(("1", "0"))
        sensor, events = self.read(p, "1", 4)
        self.assertEqual([e.value for e in events], [1, 1, 0, None])
        self.assertEqual([e.reports(1) for e in events], [False, True, False, False])
        self.assertEqual([e.reports(None) for e in events], [False, False, False, True])
        self.assertEqual(len(sensor.log), 92)
        self.assertEqual([e.clock.rear for e in events], [2048, 16384, 131072, 131072])
        self.assertEqual([e.close for e in events],
                         [5374720, 343951616, 22011836672, 1408749795584])

    def test_variants(self):
        for rules in (("",), ("1",), ("0",), ("1", ""), ("0", ""), ("10",), ("", "1")):
            for word in words(2):
                self.read(Program(rules), word, 2)

    def test_scale(self):
        p = Program(("1",))
        for word in words(2):
            row = encode(p, word)
            scale = 64 << (3*len(word))
            self.assertEqual(m.magnitude(row), scale)
            padded = replace(row, data="0"*50+row.data, start=row.start-50)
            self.assertEqual(m.magnitude(padded), scale)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the full native run")
    def test_unreduced_samples(self):
        p = Program(("1",))
        sensor, events = self.read(p, "1", 2, reduce=False)
        fast, expected = self.read(p, "1", 2)
        self.assertEqual(sensor.log, fast.log)
        self.assertEqual(events, expected)
        self.assertEqual(events[1].hits[1][0], 4727360)
        m.verify(p, "1", sensor, events)

    def test_validation(self):
        with self.assertRaises(ValueError):
            m.magnitude(Row("0000"))
        with self.assertRaises(ValueError):
            m.Sensor(Row("1", right="1"), 2)
        with self.assertRaises(ValueError):
            m.observe(Row(""), 1, 1, 0)
        with self.assertRaises(ValueError):
            m.setup(None, 1, 1, 3)
