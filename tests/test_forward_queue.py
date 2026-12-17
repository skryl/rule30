"""Stationary reads versus independent moving windows and CTS transitions."""
import unittest

from research.compass_queue.overview.compass_queue import encode
from research.forward.queue import forward_queue as f
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, words


class ForwardQueue(unittest.TestCase):
    def test_generated_heads(self):
        p = Program(("1", "0"))
        row = encode(p, "1")
        q = f.wiring(p, 0, 3)
        used, s = f.observe(row, q)
        self.assertEqual(q.dates(), (17, 19, 24, 30, 35, 36, 41, 43))
        self.assertEqual(s.raw, (0, 0, 0, 1, 0, 0, 0, 1))
        self.assertEqual(s.scan(3), 3)
        result = list(s.walk(3))
        self.assertEqual([h.value for h in result], [1, 1, 0, None])
        self.assertEqual([h.end*q.board.P for h in result], [12544, 80128, 129280, 522496])
        self.assertFalse(s.trial(2))
        self.assertTrue(s.trial(3))
        self.assertEqual(f.verify(row, s, 3), used)

    def test_marked_empty_appendant(self):
        p = Program(("1", ""))
        q = f.wiring(p, 0, 2)
        row = encode(p, "1")
        _, s = f.observe(row, q)
        self.assertTrue(s.trial(0, 0))
        self.assertFalse(s.trial(0, 1))
        self.assertTrue(s.trial(1, 1))
        self.assertFalse(s.trial(1))
        self.assertTrue(s.trial(2))
        f.verify(row, s, 2)

    def test_before_initial_end(self):
        p = Program(("0", ""))
        q = f.wiring(p, 0, 1)
        row = encode(p, "11")
        _, s = f.observe(row, q)
        self.assertIsNone(s.scan(1))
        self.assertTrue(s.trial(1, 1))
        self.assertFalse(s.trial(1))
        f.verify(row, s, 1)

    def test_earliest(self):
        p = Program(("1",))
        for n in range(2):
            x = encode(p, "0"*n)
            y = encode(p, "0"*n+"01")
            for site in (-1, 0, 5):
                q = f.wiring(p, site, n)
                t = q.dates()[-1]
                xs, ys = (sample(row, ((j, site, 4) for j in range(t+1)))[1]
                          for row in (x, y))
                self.assertEqual(xs[:-1], ys[:-1])
                self.assertNotEqual(xs[-1][0], ys[-1][0])
                self.assertEqual(xs[-1][1:], ys[-1][1:])
                _, on = f.observe(x, q)
                _, off = f.observe(y, q)
                self.assertTrue(on.trial(n))
                self.assertFalse(off.trial(n))

    def test_commands(self):
        for rules in (("1",), ("",), ("1", "0"), ("0", ""), ("10",)):
            p = Program(rules)
            q = f.wiring(p, 0, 2)
            for w in words(2):
                _, s = f.observe(encode(p, w), q)
                for n in range(3):
                    states = list(p.states(w, n))
                    self.assertEqual(s.trial(n), not states[-1][1])
                    for m in range(len(rules)):
                        self.assertEqual(s.trial(n, m), any(
                            i == m and tape.startswith("1") for i, tape in states))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the native run")
    def test_native(self):
        p = Program(("0", ""))
        row = encode(p, "10")
        for site in (0, 5):
            used, s = f.observe(row, f.wiring(p, site, 3))
            self.assertEqual([h.value for h in s.walk(3)], [1, 0, 0, None])
            self.assertEqual(f.verify(row, s, 3), used)

    def test_malformed(self):
        p = Program(("1",))
        with self.assertRaises(ValueError):
            f.wiring(p, 0, -1)
        with self.assertRaises(ValueError):
            f.wiring(p, -11, 1)
        with self.assertRaises(ValueError):
            f.Station(f.wiring(p, 0, 0), (2, 0))
        with self.assertRaises(ValueError):
            f.Station(f.wiring(p, 0, 0), (0, 0)).trial(1)
