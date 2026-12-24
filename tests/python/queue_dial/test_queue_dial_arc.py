import unittest

from research.compass_queue.overview.compass_queue import body
from research.general.rule30.rule30 import Program, words
from research.queue_dial.arc.queue_dial_arc import (
    Reader, Writer, Visit, locate, observe, replay, seed,
)


class Arc(unittest.TestCase):
    def test_raw_cones(self):
        for w in ("", "0", "1", "00", "11"):
            row = seed(w, -23)
            _, r = locate(row)
            reader = Reader(row, Program(("1",)))
            lo = row.start-80
            field = list(row.cone(lo, r+80, 80))
            peak = 0
            for t in range(1, 81):
                seen = []

                def at(z):
                    seen.append(z)
                    return field[t][r+t-z-lo]

                expected = next(z for z in range(r+t-lo+1)
                                if field[t][r+t-z-lo] != row[r-z])
                old = reader.peak
                reader.advance(at)
                self.assertEqual(seen[-expected-1:], list(range(expected+1)))
                peak = max(peak, expected+1)
                self.assertEqual(reader.peak, peak)
                self.assertEqual(old < peak, not t & (t-1))

    def test_all_rear_starts(self):
        for r in (1, 2, 4, 8, 16, 32, 64):
            for empty in (True, False):
                for s in ([2*r] if empty else range(r//2+1, r+1)):
                    for bit in "01":
                        phase = Writer(empty, bit, not s & (s-1))
                        t = s
                        while t <= s+6*r:
                            t += 1
                            previous = phase.x
                            done = phase.advance(not t & (t-1))
                            self.assertLessEqual(abs(phase.x-previous), 1)
                            self.assertTrue(-t <= phase.x <= 0)
                            if not empty and t == 4*r:
                                self.assertEqual(phase.x, -s-2*r*int(bit))
                            if done:
                                break
                        self.assertEqual((t, phase.x), (s+r*(4+2*int(bit)), 0))

    def test_zero_distance(self):
        # At s = R a high reverses immediately and starts the second trip.
        phase = Writer(False, "1", True)
        self.assertEqual((phase.x, phase.orders), (0, (3,)))
        self.assertFalse(phase.advance(False))
        self.assertEqual(phase.x, -1)

    def test_all_three_ratios(self):
        counts = set()
        for w in words(2):
            row = seed(w)
            reader = Reader(row, Program(("10", "")))
            bits = int(row.data, 2)
            for _ in range(1300):
                bits ^= (bits << 1) | (bits << 2)
                old = reader.count
                result = reader.advance(lambda z: (bits >> z) & 1)
                if result is not None:
                    counts.add(old+1)
                if result == "halt":
                    break
        self.assertEqual(counts, {2, 8, 32})

    def test_generated_low(self):
        _, visits, distance, rows = replay(Program(("0",)), "1", 300, -37)
        self.assertEqual(visits, [Visit(16, "1"), Visit(64, "0"), Visit(256, "halt")])
        self.assertEqual((rows, distance), (257, 16))

    def test_orders(self):
        for rule, t, u, distance in (("01", 448, 1024, 176), ("10", 384, 512, 64)):
            _, visits, peak, rows = replay(Program((rule, "", "")), "1", 2080, 33)
            self.assertEqual(visits, [Visit(16, "1"), Visit(t, rule[0]),
                                      Visit(u, rule[1]), Visit(2048, "halt")])
            self.assertEqual((rows, peak), (2049, distance))

    def test_tables(self):
        for w in words(2):
            for rules in (("",), ("1",), ("0", ""), ("01", "0"), ("10", "1")):
                _, visits, _, _ = replay(Program(rules), w, 1300, -5, stride=101)
                self.assertEqual(visits[0].tick, body(w)+2+(8 if w[:1] == "1" else 2))

    def test_no_timeout(self):
        visits, largest, _ = observe(seed("1"), Program(("1",)), 8200, 8192)
        self.assertEqual(visits, [Visit(2*8**n, "1") for n in range(1, 5)])
        self.assertEqual(largest, 0)
