import re
import unittest
from pathlib import Path

from research.quick_stop.cadence.quick_stop_cadence import decode, observe, replay, seed, words


class CadenceTests(unittest.TestCase):
    def test_literals_and_book(self):
        path = Path(__file__).resolve().parents[3]/"Rule30"/"QuickStopCadenceBook.lean"
        entries = {int(k): int(v, 16) for k, v in
                   re.findall(r"\| (\d+) => \((0x[0-9a-f]+),", path.read_text())}
        self.assertEqual(len(entries), 63)
        for w in words():
            raw = seed(w)
            self.assertEqual(bin(raw >> 50)[2:][::-1], w+"1")
            self.assertEqual(entries[raw >> 50], raw)
        for bad in ("012", "000000"):
            with self.assertRaises(ValueError):
                seed(bad)

    def test_all_inputs(self):
        counts = [0, 0]
        for w in words():
            a, b = replay(w), replay(w, "python")
            self.assertEqual(a.events, b.events)
            k = w[1::2].count("1")
            live = len(w) % 2 == 0 and k > 0
            counts[int(live)] += 1
            expected = None if live else 22*(len(w)+2*k)
            self.assertEqual(a.empty, expected)
            self.assertEqual(a.report, None if live else expected+32)
        self.assertEqual(counts, [49, 14])

    def test_fourth_bit(self):
        for w in words():
            if len(w) != 3:
                continue
            self.assertEqual(seed(w+"0") ^ seed(w+"1"), 1 << 53)
            for d in "01":
                a = replay(w+d)
                e = a.events[3]
                self.assertEqual((e.tick, e.site, e.bit), (74, 30, int(d)))
                self.assertEqual(e.write, d == "1")
                self.assertEqual(a.report, 120 if w[1]+d == "00" else None)

    def test_two_pairs(self):
        a = replay("01010")
        self.assertEqual([e.tick for e in a.events if e.write], [30, 74])
        self.assertEqual(a.events[4].tape, "00101")
        self.assertEqual([e.site for e in a.events[5:9]], [30, 31, 30, 31])
        self.assertEqual([e.bit for e in a.events[5:9]], [0, 1, 0, 1])
        self.assertEqual((a.empty, a.report), (198, 230))

    def test_recurring(self):
        for d in (0, 1):
            _, pins = observe("010"+str(d), 2500)
            t = 91
            for j in range(96):
                p = pins[t]
                self.assertEqual((p.clock, p.head, p.extra), (j % 2, j % 2, d))
                self.assertEqual(decode(pins, t), ("1" if j % 2 else "01")+"01"*d)
                t += p.step
