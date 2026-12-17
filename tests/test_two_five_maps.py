from itertools import product
from pathlib import Path
import re
from unittest import TestCase

from research.two.five_maps import two_five_maps as maps
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two_feedback.full.two_feedback_search import path


class FiveMaps(TestCase):
    def test_layers(self):
        self.assertEqual([len(p) for p in maps.layers()], [1, 9, 75, 576, 2414, 3125])
        root = Path(__file__).resolve().parents[1]
        chunks = (root / "Rule30/TwoFiveLibrary.lean").read_text().split("#[", 1)[1].split("]", 1)[0]
        self.assertEqual(tuple(int(z, 16) for z in re.findall(r"0x[0-9a-f]+", chunks)), maps.chunks())
        for f in product(range(5), repeat=5):
            w = maps.compile_map(f)
            self.assertEqual(len(w), 5)
            self.assertEqual(tuple(maps.execute(w, i) for i in range(5)), f)

    def test_boundaries(self):
        for k, q in enumerate(maps.CODES):
            for i, x in enumerate(PACKETS):
                w = 8
                for c in (q, 140453):
                    a, b, _ = path((x << 19) | c, w+19, 13)
                    w, x = b[-1], a[-1]
                self.assertGreaterEqual(w, 8)
                self.assertEqual(x & 255, PACKETS[maps.MAPS[k][i]])

    def test_machine(self):
        tables = ((3, 1, 2, 4, 4), (4, 2, 3, 1, 0), (0, 1, 2, 3, 0))
        for s in range(5):
            trace = maps.replay(tables, s)
            states = [s]
            for t in tables:
                states.append(t[states[-1]])
            self.assertEqual(trace.states[::5], tuple(states))
            self.assertEqual(trace.hits, (trace.date,) if states[-1] == 0 else ())

    def test_latched(self):
        for flags in product(range(2), repeat=4):
            qs = tuple(maps.tests((flags[:2], flags[2:])))
            for k in (None, 0, 1, 2, 3):
                vals = [b ^ (i == k) for i, b in enumerate(flags)]
                trace = maps.physical(qs, 4, flip=k)
                good = all(vals[:2]) or all(vals[2:])
                self.assertEqual(trace.hits, (trace.date,) if good else ())
                self.assertEqual(trace.states[-1], 0 if good else 4)
                self.assertEqual(trace.commands, qs)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            maps.compile_map((1, 2))
        with self.assertRaises(ValueError):
            tuple(maps.tests(((),)))
        with self.assertRaises(ValueError):
            maps.physical((), 4, flip=0)
