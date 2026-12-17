from research import REPO_ROOT
from itertools import islice
from pathlib import Path
from unittest import TestCase

from research.compass.pilot import compass_pilot as p
from research.compass.tally.compass_tally import evolve
from research.general.rule30.rule30 import words


class TestCompassPilot(TestCase):
    def test_reference(self):
        for w in words(10):
            steps = len(w)+4*w.count("1")
            states = p.ring.PILOT.states(w, steps)
            self.assertEqual(p.classify(w), any(i == 2 and u.startswith("1") for i, u in states))

    def test_certificates(self):
        # Independently rebuild both breadth-first trees and every signature.
        access = {0: 0}
        for i, row in enumerate(p.TRANSITION):
            for bit, j in enumerate(row):
                access.setdefault(j, 2*i+bit)
        suffix = {p.FLAG: 0}
        columns = [p.FLAG]
        for i, col in enumerate(columns):
            for bit in (0, 1):
                nxt = tuple(col[row[bit]] for row in p.TRANSITION)
                if nxt not in suffix:
                    suffix[nxt] = 2*i+bit
                    columns.append(nxt)
        signatures = [sum(b << i for i, b in enumerate(row)) for row in zip(*columns)]
        self.assertEqual(list(access), list(range(70)))
        self.assertEqual(len(set(signatures)), 70)
        self.assertEqual(len(columns), 70)

        def check(module, name, code, bits):
            packed = sum(n << (bits*i) for i, n in enumerate(code))
            path = REPO_ROOT / "Rule30" / f"CompassPilot{module}.lean"
            self.assertIn(f"def {name} : Nat := {packed:#x}\n", path.read_text())

        check("Table", "values", [i+3*j+9*m for i, j, m in p.STATES], 13)
        check("Table", "zeroes", [a for a, _ in p.TRANSITION], 7)
        check("Table", "ones", [b for _, b in p.TRANSITION], 7)
        check("Table", "accepting", p.FLAG, 1)
        check("Minimal", "access", access.values(), 8)
        check("Minimal", "suffixes", suffix.values(), 8)
        check("Minimal", "signature", signatures, 70)

    def test_all_shifts(self):
        for h in (1, 2, 4, 8):
            for seed in range(1 << h):
                a = f"{seed:0{h}b}"
                trace = (a+"".join(str(1-int(b)) for b in a))*2
                mask = p.solve(trace[:h+1])
                for i in range(2*h):
                    got = sum(int(m)*int(trace[i+j]) for j, m in enumerate(mask)) % 2
                    self.assertEqual(got, i//h)

    def test_schedule(self):
        prev = None
        for e in islice(p.schedule("ring"), 11):
            self.assertEqual(e.ray, -p.ring.distance(e.k))
            self.assertEqual(e.end, (7*p.ring.P << e.k)+1)
            if prev:
                pause = prev.ray-e.ray
                self.assertTrue(0 < pause < 4*p.ring.P << prev.k)
                self.assertLess(prev.end+pause, e.start)
            prev = e

    def test_ring(self):
        for w in words(3):
            name, report = p.replay("ring", w, "columns")
            self.assertEqual(name, "columns")
            self.assertEqual(report.letters, w)
            self.assertEqual(report.marked, p.classify(w))
            self.assertEqual(report.tick, 1 if not w else (224 << (4*len(w)-2))+1)
        self.assertEqual(p.replay("ring", "1")[1], p.replay("ring", "1", "columns")[1])

    def test_queue(self):
        e = next(p.schedule("queue"))
        width = -e.ray
        x = int(p.PANEL.header[::-1], 2) << width
        self.assertEqual(evolve(x, p.PANEL.P) & ((1 << width)-1), 1)
        report = p.replay("queue", "1")[1]
        self.assertEqual((report.tick, report.marked, report.letters), (117440513, False, "1"))

    def test_malformed(self):
        for bits in ("", "0", "00", "1111", "012", "10000x"):
            with self.assertRaises(ValueError):
                p.solve(bits)
        with self.assertRaises(ValueError):
            p.classify("x")
        with self.assertRaises(ValueError):
            next(p.schedule("ghost"))
