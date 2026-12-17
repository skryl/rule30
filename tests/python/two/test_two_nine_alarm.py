"""All 512 packet predicates and uninterrupted stationary receiver checks."""
from itertools import product
from pathlib import Path
import re
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve
from research.two.nine.two_nine import PACKETS, WIDTH
from research.two.nine_alarm.two_nine_alarm import BOTH_ZERO, SHORT, SPATIAL, board, payload, predicate, selector, selectors, trits
from research.two.nine_pair.two_nine_pair import step


class Masks(unittest.TestCase):
    def test_all_decisions(self):
        for mask in range(512):
            commands = selector(mask)
            self.assertEqual(len(commands), 22)
            for i, packet in enumerate(PACKETS):
                a = packet | (0x9753 << WIDTH[i])
                for q in commands:
                    a = evolve((a << 19) | q, 13)
                self.assertEqual(a & 3, 3-((mask >> i) & 1))

    def test_lean(self):
        src = Path(__file__).resolve().parents[3]/"Rule30"/"TwoNineSenseBook.lean"
        stored = [int(s, 16) for s in re.findall("0x[0-9a-f]+", src.read_text())]
        plans = []
        for p, tip in selectors()[:256]:
            code = 1
            for k in reversed(p):
                code = code*4+k
            plans.append(code*16+tip)
        self.assertEqual(stored, plans)
        for m in range(256):
            u, v = selector(m), selector(511-m)
            self.assertEqual(u[:-1], v[:-1])
            self.assertEqual(u[-1] ^ v[-1], 1)

    def test_domain(self):
        self.assertEqual(predicate(lambda x, y: x == y == 0), BOTH_ZERO)
        for m in (-1, 512, True):
            with self.assertRaises(ValueError):
                selector(m)
        for x in (-1, 3, 0.5):
            with self.assertRaises(ValueError):
                payload(x, 0)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Orbits(unittest.TestCase):
    def test_four_pins(self):
        mask = predicate(lambda x, y: x == y)
        z = board((), 0, 0, mask)
        for x, y in product(range(3), repeat=2):
            b = board((), x, y, mask)
            self.assertEqual(b.duration, 325)
            self.assertEqual(b.result(), x == y)
            self.assertEqual((b.row.left, b.row.start, b.row.right),
                             (z.row.left, z.row.start, z.row.right))
            home = b.station+6*(b.duration//13)
            diff = {i+b.row.start-home for i, (a, v) in
                    enumerate(zip(b.row.data, z.row.data, strict=True)) if a != v}
            self.assertEqual(diff, {k for k, p in ((2, x == 1), (5, x == 2),
                                                    (7, y == 1), (4, y == 2)) if p})

    def test_one_branch(self):
        p = [("branch", False)]
        for x in (0, 1):
            b = trits(p, x, 0)
            self.assertEqual(b.duration, 884)
            self.assertEqual(b.result(), bool(x))
            self.assertEqual(SHORT.scan(b), 198551 if x else None)
            self.assertEqual(SPATIAL.scan(b), 198542 if x else None)

    def test_live_program(self):
        p = [("move", False), ("move", False), ("branch", False), ("ifZero", True)]
        mask = predicate(lambda x, y: x > y)
        for x, y in product(range(3), repeat=2):
            u, v = x, y
            for op, arg in p:
                u, v = step(op, arg, u, v)
            b = trits(p, x, y, mask)
            self.assertEqual(b.result(), u > v)
            self.assertEqual(b.duration, 325+559*len(p))
            self.assertTrue(331*197+2126 <= len(b.row.data) <= 331*197+2226)
