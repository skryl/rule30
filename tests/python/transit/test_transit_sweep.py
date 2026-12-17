import re
import unittest
from itertools import product

from research.transit.instruction.transit_instruction import ROOT
from research.transit.sweep.transit_sweep import calibrated, gate, prefix, program, replay


class SweepTest(unittest.TestCase):
    def test_seed(self):
        s = prefix()
        self.assertEqual(len(s), 87868)
        path = ROOT / "Rule30/TransitSweepData.lean"
        blocks = re.findall(r"0x([0-9a-f]{128})", path.read_text())
        self.assertEqual(int("".join(blocks), 16), int(s[::-1], 2))
        c = calibrated()
        self.assertEqual(c.taps, (3, 8, 29, 400, 87867))
        for t in range(32):
            for i, j in enumerate(c.taps):
                h = c.rows[(t + (1 << i)) % 32]
                self.assertEqual((h ^ c.rows[t]) & ((2 << j)-1), 1 << j)

    def test_signed_gates(self):
        u, v = gate(0), gate(1)
        self.assertEqual((u.flight, v.flight), (12, 43918))
        self.assertEqual((u.start, v.start), (0, 19))
        self.assertEqual((u.signs, v.signs), ((1, 1, 0), (1, 0, 1)))
        for g in (u, v):
            self.assertEqual({g.word(q) for q in range(8)}, set(product(range(2), repeat=3)))
            for q in range(16):
                self.assertEqual(g.apply(*g.word(q)), g.output(q))
            for f, d in product(range(4), range(2)):
                self.assertEqual(g.apply(d, *g.code(f)), f >> d & 1)

    def test_handoff(self):
        u, v = gate(0), gate(1)
        waits = {}
        for q in range(256):
            r = u.route(q, v)
            delay = v.tick(r)-u.tick(q)
            self.assertEqual(waits.setdefault(u.word(q)[:2], delay), delay)
            self.assertGreater(delay, u.flight+1)
            self.assertEqual(v.word(r)[0], u.output(q))
            self.assertEqual(u.route(q+4, v), r+1)
            self.assertEqual(u.output(q+4), 1-u.output(q))
        self.assertEqual(len(waits), 4)

    def test_scripts(self):
        u, v = gate(0), gate(1)
        seen = set()
        for d, f, g in product(range(2), range(4), range(4)):
            q = program(d, f, g)
            r = u.route(q, v)
            self.assertEqual(u.output(q), f >> d & 1)
            self.assertEqual(v.output(r), g >> (f >> d & 1) & 1)
            seen.add(q)
        self.assertEqual(seen, set(range(32)))

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_native(self):
        replay()


if __name__ == "__main__":
    unittest.main()
