from itertools import product
from unittest import TestCase, skipUnless

from research.compass_bell.overview.compass_bell import Target
from research.compass_queue.overview.compass_queue import encode as install
from research.compass.siren.compass_siren import FLAG, body
from research.compass.swing.compass_swing import compact, fast, observe
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class TestSwing(TestCase):
    def test_exhaustive_small(self):
        for n in range(1, 4):
            for rules in product(words(1), repeat=n):
                for mark in range(n):
                    p = Target(Program(rules), mark)
                    for w in words(2):
                        log = fast(p, w, 48)
                        original = p.program.states(w, 12)
                        expected = next((4*i for i, (k, data) in enumerate(original)
                                         if k == mark and data.startswith("1")), None)
                        first = next((i for i, e in enumerate(log) if e.lit), None)
                        if expected is not None and expected < 48:
                            self.assertEqual(first, expected)
                        else:
                            self.assertIsNone(first)
                        for i, e in enumerate(log):
                            self.assertGreater(e.seen, e.start)
                            if e.turns:
                                h, u, v = e.turns
                                self.assertTrue(e.seen < h < u < v < e.end)
                            if e.pair:
                                self.assertLess(first, i)

    def test_generated(self):
        p = Target(Program(("1", "", "", "")), 1)
        log = fast(p, "1", 36)
        self.assertEqual([i for i, e in enumerate(log[:12]) if e.lit], [4, 9, 10])
        self.assertEqual([i for i, e in enumerate(log[:20]) if e.pair], [10, 14, 18])
        self.assertGreater(log[-1].end.bit_length(), 128)
        self.assertEqual(log[0].end, 9592841)
        self.assertEqual(log[4].turns[1], 20937963225)

    def test_live_silent(self):
        p = Target(Program(("10", "")), 1)
        log = fast(p, "10", 256)
        self.assertEqual(len(log), 256)
        self.assertFalse(any(e.pair or e.lit for e in log))

    def test_literal_swing(self):
        for output, end, contact in [("0000", 18729, 9401), ("1000", 18745, 9401),
                                     (FLAG, 19881, 9977)]:
            log, film = compact("1", [output, "", "", "", ""], 5)
            self.assertEqual([e.head for e in log], [1, *map(int, output)])
            e = log[0]
            self.assertEqual(e.turns, (57, contact, contact+64))
            self.assertEqual((e.mark, e.lit, e.end), (-29, output == FLAG, end))
            self.assertEqual(log[3].pair, output == FLAG)
            self.assertEqual(log[1].pair, output == "1000")  # singleton outside the compiler
            self.assertEqual(film.position, 0)
            self.assertEqual(e.end-e.seen, body(output)*8)

    def test_surviving_zero(self):
        events, film = compact("10", [FLAG, "", "", "", "", ""], 6)
        self.assertEqual([e.head for e in events], [1, 0, 0, 1, 1, 0])
        self.assertTrue(events[4].pair)
        self.assertEqual(events[0].end-events[0].seen, 64*body(FLAG))
        self.assertEqual(film.position, 0)

    def test_reject_shortcuts(self):
        with self.assertRaises(ValueError):
            compact("1", ["0"])
        with self.assertRaises(ValueError):
            compact("1", [FLAG], depth=4)

    @skipUnless(EXE.is_file(), "exact native light cones")
    def test_native(self):
        log, film = compact("1", [FLAG, "", "", "", ""], 5, verify=True)
        self.assertTrue(log[3].pair)
        self.assertEqual(film.check()[1], log[-1].end)
        log, film = observe(install(Program(("",)), "10"), 1, 1, 3, verify=True)
        self.assertEqual([e.head for e in log], [1, 0, None])
        self.assertEqual(film.check()[1], log[-1].end+1)
