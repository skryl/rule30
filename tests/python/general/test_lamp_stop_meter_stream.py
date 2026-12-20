"""Arithmetic and installation checks for the sign-comparison stream."""

from itertools import product
import unittest

from research.general.lamp_stop import octave_meter as meter
from research.general.lamp_stop.octave_meter_stream import (
    aim, cap, distance, edge, gate, install, layout, length, port, replay, schedule, ticks,
)


def evaluate(x, script):
    tests = []
    d = 1
    for c in script:
        if c == "?":
            tests.append(x)
            d = 1
            continue
        if c in "Nn":
            d ^= 1
        if c in "10+-":
            d = int(c in "1+")
        if c in "HN01":
            x += 2*d-1
    return tests, x


class MeterStream(unittest.TestCase):
    def test_gates(self):
        for g in range(1, 8):
            code = gate(g)
            width = code.count(".")*1194+(len(code)-code.count("."))*4983
            self.assertEqual(width, ticks(g)+distance(g))
            self.assertEqual(68*(length(g)-g), 3060*g+68)
        for script in ["", "?", "HH?N?", "?H?00?+", "-Nn??H"]:
            B = 5
            tape = layout(B, script)
            bars = tape.count(".")
            self.assertEqual(bars*1194+(len(tape)-bars)*4983+1194,
                             port(B, script)+519+aim(B, script)+414)

    def test_comparison(self):
        for script in map("".join, product("HN01hn+-?", repeat=3)):
            positions = set()
            for q, w, x in [("01", "00", 0), ("01", "11", 1), ("10", "00", 2), ("11", "11", 3)]:
                checks, answer = evaluate(x, script)
                p = schedule(q, w, script)
                positions.add(tuple(t.site for t in p.checks))
                self.assertEqual([t.count for t in p.checks], checks)
                self.assertEqual([t.bit for t in p.checks], [int(z <= 0) for z in checks])
                self.assertEqual(p.hit, aim(3, script)-11940*answer if answer > 0 else None)
                for k, c in enumerate(p.checks):
                    h = schedule(q, w, script, flip=k)
                    self.assertIsNone(h.hit)
                    a = h.checks[k]
                    self.assertEqual((c.site, c.tick), (a.site, a.tick))
                    self.assertEqual(c.hop+a.hop, 1776)
                    self.assertEqual(a.next_tick-c.next_tick, a.delay)
                    self.assertEqual(a.next_site-c.next_site, a.delay)
                    self.assertGreaterEqual(a.delay, 3060*7+68)
            self.assertEqual(len(positions), 1)
        self.assertEqual(schedule("00", "11", "1??").checks, ())

    @unittest.skipUnless(meter.EXE.is_file() and meter.PIN.is_file(),
                         "build orbit_fast and hidden_tile_pin")
    def test_inverse(self):
        for t in (17, 100, 1063, 30000):
            for p in (0, 1, 19, 33):
                self.assertEqual(edge(t, p), cap(t, p)[-16:])
        a = install("01", "10", "")
        b = install("01", "10", "", cone_only=True)
        self.assertEqual(a.data[b.start-a.start:], b.data)

    @unittest.skipUnless(meter.EXE.is_file(), "build orbit_fast")
    def test_alarm(self):
        for q, w, first in [("1", "0", None), ("1", "1", 13864), ("0", "1", None)]:
            engine, result = replay(q, w, "", scan=True)
            self.assertEqual(result.hit, first)
            self.assertTrue(engine)


if __name__ == "__main__":
    unittest.main()
