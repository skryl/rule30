from itertools import product
from pathlib import Path
import re
from unittest import TestCase

from research.general.orbits.orbits import sample
from research.two_feedback.five.two_feedback_five import board, evaluate, replay
from research.two_feedback.serial.two_feedback_serial import clock
from research.two_reach.first.two_reach_first import dense
from research.two_reach.east import two_reach_east as east

ROOT = Path(__file__).resolve().parents[3] / "Rule30"


class EastTest(TestCase):
    def test_lean_witnesses(self):
        def lean(name):
            return (ROOT / f"TwoReachEast{name}.lean").read_text()

        literals = tuple(int(x, 16) for x in re.findall(r"0x[0-9a-f]+", lean("Phase")))
        self.assertEqual(literals, east.WORDS+(east.STOCK,))
        self.assertEqual(east.TAPS, (0, 510, 525, 535, 514, 215, 509, 507,
                                     536, 505, 212, 517, 529, 521, 534, 1))
        plans = {"Phase": [], "Write": [], "Zero": []}
        for name, q, b, (rows, widths, plan) in east.certificates():
            plans[name].append(plan)
            self.assertEqual(sum(map(int, plan)), len(rows)-1)
            if name == "Zero":
                i = 546 if b else 527
                self.assertGreater(widths[-1], i)
                self.assertEqual((rows[-1] >> i) & 1, b)
            else:
                self.assertGreaterEqual(widths[-1], 537)
                nxt = q+1 if name == "Phase" else east.update(q, b)+2
                self.assertEqual(rows[-1] & east.MASK, east.WORDS[nxt % 4])
        for name, generated in plans.items():
            self.assertEqual(generated, re.findall(r'"([13]+)"', lean(name)))

    def test_raw_counter(self):
        for n in (0, 1, 2, 3, 4, 8, 13):
            r = east.counter(n)
            self.assertEqual((r.start, len(r.data)), (-12418, 12418+537+285*n))
            self.assertEqual("".join(str(r[-1-i]) for i in range(35000)), clock(35000))
            self.assertEqual(east.east(n).bit_length(), 536+285*n)
            windows = [(195*k+t, site-90*k, size)
                       for k in range(5)
                       for t, site, size in ((0, 0, 537+285*(n+k)+8),
                                             (1, 547, 1), (9, 536, 1))]
            _, runs = sample(r, windows)
            for k, (s, positive, zero) in enumerate(zip(*[iter(runs)]*3)):
                w = int(s[::-1], 2)
                self.assertEqual(w, east.east(n+k))
                self.assertEqual((int(positive), int(zero)), (n+k != 0, n+k == 0))
                for table, i in enumerate(east.TAPS):
                    self.assertEqual(w >> i & 1, table >> ((n+k) % 4) & 1)

    def test_raw_intervention(self):
        for q, w in enumerate(east.WORDS):
            traces = []
            for c in (0, 1):
                r = east.row(east.write(w, c), 537)
                windows = [(t, -(6*t//13), 9) for t in range(390)]
                windows.extend((390+195*k, -180-90*k, 537) for k in range(6))
                _, raw = sample(r, windows)
                traces.append(raw)
                for k, line in enumerate(raw[-6:]):
                    self.assertEqual(int(line[::-1], 2),
                                     east.WORDS[(east.update(q, c)+2+k) % 4])
            a, b = traces
            self.assertEqual(a[:-6], b[:-6])
            self.assertEqual([u[505] != v[505] for u, v in zip(a[-6:], b[-6:])],
                             [q == 3]*6)

    def test_archive_bijection(self):
        for n in range(1, 5):
            for s, delay in ((0, 0), (2, 71), (4, 155)):
                seen = set()
                for w in product((0, 1), repeat=n):
                    t = 39*n+delay
                    _, raw = sample(dense(w+(1, 1, 0), s),
                                    [(t, t-1-57*j, 1) for j in range(n)])
                    seen.add(tuple(raw))
                    self.assertEqual(east.archive(map(int, raw), s, delay), w)
                self.assertEqual(len(seen), 1 << n)

    def test_independent_payload(self):
        for s, r in product(range(5), repeat=2):
            data = (1, s % 2, 1, r % 2)
            prefix = east.payload(data, s, r, 3, 7)
            self.assertEqual(len(prefix), len(data)+5)
            self.assertEqual(evaluate(prefix, s), r)
            for p in ((0, 0, 1), (1, 0, 1)):
                w = prefix+p
                t = 39*len(w)+7
                _, raw = sample(dense(w, s),
                                [(t, t-1-57*j, 1) for j in range(len(data))])
                self.assertEqual(tuple(map(int, raw)), data)
                self.assertEqual(evaluate(w, s), evaluate(p, r))
        data = (1, 0, 1, 1, 0)
        prefix = east.payload(data, 4, 0, 1)
        for p in ((0,), (1,)):
            w = prefix+p
            r = board(w, 4)
            origin = r.start+len(r.data)-8
            t = 39*len(w)
            _, raw = sample(r, [(t, origin+t-1-57*j, 1) for j in range(len(data))])
            self.assertEqual(tuple(map(int, raw)), data)
            log = replay(w, 4)
            self.assertEqual(log.hits, (log.date,) if evaluate(p, 0) == 0 else ())

    def test_invalid(self):
        with self.assertRaises(ValueError):
            east.counter(-1)
        with self.assertRaises(ValueError):
            east.write(0, 2)
        with self.assertRaises(ValueError):
            east.update(4, 1)
        with self.assertRaises(ValueError):
            east.row(8, 3)
        with self.assertRaises(ValueError):
            east.archive((1, 2))
        with self.assertRaises(ValueError):
            east.payload((), 0, 0, -1)
