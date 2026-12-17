"""Strictly local contact protocols and independent direct physical replay."""
import unittest

from research.compass_queue.overview.compass_queue import encode, header
from research.forward.duet.forward_tandem import Cursor
from research.forward.bounce import forward_bounce as bounce
from research.forward.local import forward_local as local
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, Row, words


class ForwardLocal(unittest.TestCase):
    def read(self, rules, word, bound):
        p = Program(rules)
        args = (encode(p, word), len(rules), len(header(p)), bound)
        direct = local.observe(*args)
        local.validate(p, word, direct)
        reference = bounce.observe(*args)
        bounce.validate(p, word, reference)
        for r, e in zip(reference.events, direct.events, strict=True):
            self.assertEqual((r.slot, r.value), (e.slot, e.value))
            self.assertEqual(r.start+e.lag, e.start)
            self.assertEqual(r.seen+e.new_lag, e.seen)
            self.assertEqual(r.finish+e.new_lag, e.finish)
        self.assertEqual(len(direct.tail), direct.strip.tick-direct.strip.p+1)
        self.assertEqual(direct.bells[0].kind, "first")
        return direct

    def test_startup_read(self):
        for w in words(2):
            trial = self.read(("",), w, 4)
            self.assertEqual([e.value for e in trial.events], [int(b) for b in w]+[None])
            self.assertTrue(trial.events[-1].reports(None))
            self.assertEqual([b.kind for b in trial.bells], ["first", "skip"])

    def test_counter_reset(self):
        s = local.Sensor(5)
        for _ in range(7):
            self.assertTrue(s.move(2))
        self.assertEqual(s.h, 7)
        # Choose the left ray. At tick 5 the count is too short.
        for _ in range(5):
            s.move(3 if s.side is None else 0)
        self.assertIsNone(s.signal(0))
        for _ in range(5):
            s.move(0)
        self.assertEqual(s.signal(0), 2)
        self.assertIsNone(s.signal(1))
        s.move(1)
        self.assertEqual(s.zeros, 0)
        self.assertEqual(s.h, 7)

    def test_append_to_empty(self):
        trial = self.read(("0",), "1", 3)
        self.assertEqual([e.value for e in trial.events], [1, 0, None])
        self.assertEqual([e.seen for e in trial.events], [8779, 73296, 97873])
        self.assertEqual(trial.bells[2:4],
                         [local.Bell("rise", 15953, 17), local.Bell("fall", 32337, 17)])
        self.assertEqual(len(trial.strip.samples), len(header(Program(("0",))))+1)

    def test_marked_generated_one(self):
        trial = self.read(("1", ""), "1", 3)
        self.assertEqual([e.reports(1) for e in trial.events], [False, True, False])
        self.assertEqual(trial.events[1].seen, trial.events[1].finish)
        self.assertGreater(trial.events[1].lag, 0)

    def test_serial_header(self):
        for rules in (("0", "1"), ("1", ""), ("01",), ("", "1", "")):
            p = Program(rules)
            d = len(header(p))
            strip = Cursor(encode(p, "1"), d)
            table = local.serial(strip, len(rules))
            self.assertEqual(table, [list(map(int, w)) for w in rules])
            self.assertEqual(strip.tick, strip.p)
            self.assertEqual(len(set(i for _, i, _ in strip.samples)), 1)
            self.assertTrue(all(len(b) == 2 for _, _, b in strip.samples))

    def test_bad_dimensions(self):
        with self.assertRaises(ValueError):
            local.observe(Row(""), 2, 1, 1)
        with self.assertRaises(ValueError):
            local.observe(Row(""), 1, 1, 0)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the native cross-check")
    def test_native_columns(self):
        p = Program(("0",))
        t = self.read(p.rules, "1", 3)
        local.verify(p, "1", t)
