from itertools import product
from unittest import TestCase, skipUnless

from research.compass_bell.overview import compass_bell as bell
from research.compass.seal.compass_seal import Entry, Reading, check, measure, replay, serial
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


EMPTY = bell.Target(Program(("",)), 0)
FOUR = bell.Target(Program(("1", "", "", "")), 1)


def legal(p, w, steps):
    used = ""
    for phase, tape in p.program.states(w, steps):
        yield Entry(p, w, used, tape, phase == p.mark and tape.startswith("1"))
        used += tape[:1]


class TestSeal(TestCase):
    def test_no_self_support(self):
        p = bell.Target(Program(("11",)), 0)
        self.assertEqual("1"+"1", ""+p.program.rules[0])
        self.assertFalse(check(p, "", "1", "1"))
        self.assertFalse(check(p, "0", "01", "1"))
        self.assertTrue(check(p, "1", "111", "1111"))
        for w in ("", "0"):
            used = w+"1"
            t = 32*(serial(p, used, "1")-serial(p, "", w))+1
            _, (row,) = replay(p, w, [t])
            self.assertTrue(row.bit)
            self.assertFalse(row.alarm())

    def test_stream_equations(self):
        for rules in product(words(1), repeat=2):
            p = bell.Target(Program(rules), 1)
            for w in words(3):
                valid = {(z.used, z.tape) for z in legal(p, w, 3)}
                for u, v in product(words(3), repeat=2):
                    self.assertEqual(check(p, w, u, v), (u, v) in valid)

    def test_dates(self):
        for p in (EMPTY, FOUR, bell.Target(Program(("101", "10", "11")), 2),
                  bell.Target(Program(("1",)*32), 29, 5)):
            for w in words(3):
                before = serial(p, "", w)
                self.assertEqual(before, bell.launch(p, bell.encode_program(p), 0, w))
                events = list(legal(p, w, 40))
                times = [32*(serial(p, z.used, z.tape)-before)+1 for z in events]
                self.assertEqual(times[0], 1)
                self.assertEqual(times, sorted(set(times)))
                ticks = [t+d for t in times for d in (-1, 0, 1, 32)]
                _, rows = replay(p, w, ticks)
                self.assertEqual([z.command() for z in rows[1::4]], events)
                self.assertEqual([z.alarm() for z in rows[1::4]], [e.pulse for e in events])
                self.assertTrue(all(z.command() is None for i, z in enumerate(rows) if i%4 != 1))

    def test_written_mark(self):
        t = 32*(serial(FOUR, "1", "1")-serial(FOUR, "", "1"))+1
        self.assertEqual(t, 467966448417)
        _, (x, early, y) = replay(FOUR, "1", [1, 232138298145, t])
        self.assertTrue(early.bit)
        self.assertIsNone(early.command())
        self.assertFalse(x.alarm())
        self.assertTrue(y.alarm())
        self.assertEqual(y.command(), Entry(FOUR, "1", "1", "1", True))

    def test_malformed(self):
        for window in ("", "1", "0"*152, "1"*302):
            with self.assertRaises(ValueError):
                measure(window, 0)
        for l, r in product(range(-30, 30), repeat=2):
            self.assertIsNone(Reading(l, r, True).command())
        with self.assertRaises(ValueError):
            replay(EMPTY, "", [2, 1])

    @skipUnless(EXE.is_file(), "the full packed patch needs the native runner")
    def test_full_windows(self):
        ticks = [0, 1, 2, 32, 33, 64, 97, 101, 417]
        _, rows = replay(EMPTY, "", ticks, full=True)
        self.assertEqual(rows, replay(EMPTY, "", ticks, backend="python")[1])
        self.assertEqual(rows[1], Reading(-275395, 7, False))
        self.assertEqual(rows[1].command(), Entry(EMPTY, "", "", "", False))
        self.assertTrue(rows[6].bit)
        self.assertFalse(any(r.alarm() for r in rows))
