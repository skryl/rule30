"""Physical tests of the four-state three-debit transfer."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape.quad_arithmetic.double_tape_quad_arithmetic import Byte, RETURN, bank, gate, report, transfer
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve
from research.two_feedback.five.two_feedback_five import PACKETS

FAST = INVERSE_EXE.is_file() and EXE.is_file()


class Local(unittest.TestCase):
    def test_every_gate(self):
        # B C F, in the order of the three requested debits.
        launch = ((0, 0, 1), (0, 1, 1), None, (1, 1, 1), None)
        second = ((0, 0, 0), (0, 0, 1), (0, 1, 0), None, (1, 0, 1))
        upper = ((0, 0, 1), (0, 0, 0), (0, 1, 0), None, (1, 0, 0))
        relay = ((0, 0, 1), (0, 0, 0), (0, 1, 1), None, (1, 1, 1))
        for p, states in enumerate((launch, second, upper, relay)):
            self.assertEqual(gate(p, 0)[1] ^ gate(p, 1)[1], 1 << 18)
            for s, pending in enumerate(states):
                if pending is None:
                    continue
                b, c, f = pending
                for d in (0, 1):
                    pre, word, *rest = gate(p, d)
                    for tail in range(256):
                        z = evolve(pre+((PACKETS[s]+(tail << 8)) << 19), 13)
                        r = word+(z << 19)
                        t = 3 if p == 3 else 2
                        a = d ^ b
                        m = a ^ c
                        g = m ^ f
                        self.assertEqual([evolve(r, j) >> 18 & 1 for j in (t, t+1, t+2)], [a, m, 1-g])
                        r = evolve(r, 13)
                        for q in rest:
                            r = evolve((r << 19) | q, 13)
                        after = (b & (1-d), c & (1-a), f & (1-m))
                        table = second if p in (0, 3) else upper
                        self.assertEqual(PACKETS.index(r & 255), table.index(after))

    def test_placement(self):
        for kind in ("initial", "high", "relay"):
            for v in (0, 1, 2, 255):
                self.assertEqual(Byte(kind, v).loop().period, 9170)
        self.assertEqual(RETURN, (2, 3, 1, 3, 0))
        for args in (("initial", 256, 1), ("relay", 0, 0), ("invalid", 2), ("initial", -1)):
            with self.assertRaises(ValueError):
                bank(*args)


@unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_boundaries(self):
        for x, y in ((0, 0), (1, 1), (2, 1), (3, 2), (4, 255), (256, 257), (65538, 65536)):
            r = transfer(x, y)
            self.assertEqual(r.request, min(x, 3))
            self.assertEqual(r.x[-1].after, r.request)
            self.assertEqual(r.y[0].before, r.request)
            self.assertEqual(r.y[-1].after, 3-max(r.request-y, 0))
            for entries, word, steps in ((r.x, x, 3), (r.y, y, r.request)):
                mod = 1 << (8*len(entries))
                self.assertEqual(r.word(entries, "opened"), word)
                for i, field in enumerate(("first", "second", "third"), start=1):
                    self.assertEqual(r.word(entries, field), (word-max(0, steps+i-3)) % mod)

    def test_one_pin(self):
        a = transfer(1, 1, state=0)
        b = transfer(1, 1)
        self.assertEqual((a.request, b.request), (3, 1))
        self.assertEqual(a.row.start, b.row.start)
        self.assertEqual([i+a.row.start for i, (x, y) in enumerate(zip(a.row.data, b.row.data))
                          if x != y], [-2])

    def test_alarm(self):
        baseline, normal = report(2, 1, test=(2,))
        self.assertEqual((baseline.date, baseline.erase), (25000, 34696))
        self.assertEqual(baseline.hits(), [25000])
        self.assertEqual((normal.x[-1].after, normal.y[-1].after), (2, 2))
        self.assertEqual(normal.word(normal.y, "third"), 255)
        for change in ((0, 1), (5, 2), (7, 3)):
            p, alt = report(2, 1, test=(2,), edit=change)
            self.assertEqual(p.row, baseline.row)
            self.assertNotEqual(alt.y[-1].after, 2)
            self.assertEqual(p.hits(flip=alt.flip), [])
        p, earlier = report(2, 1, test=(2,), state=0)
        self.assertEqual(p.hits(), [])
        self.assertEqual(earlier.request, 3)
        self.assertEqual([i+p.row.start for i, (x, y) in enumerate(zip(
            baseline.row.data, p.row.data)) if x != y], [-2])

    def test_deficit(self):
        for x, y in ((0, 0), (3, 2), (256, 3)):
            p, result = report(x, y, full=False)
            self.assertEqual(p.hits(), [p.date] if min(x, 3) <= y else [])
            self.assertEqual(result.request, min(x, 3))

    def test_every_position(self):
        normal = transfer(2, 1, size_x=2)
        self.assertEqual((normal.request, normal.word(normal.y, "third")), (2, 255))
        seen = set()
        for i in range(16):
            for write in (1, 2, 3):
                changed = transfer(2, 1, size_x=2, edit=(i, write))
                self.assertEqual(changed.row, normal.row)
                self.assertEqual(changed.word(changed.x, "opened"), 2)
                self.assertEqual(changed.word(changed.y, "opened"), 1)
                self.assertEqual(changed.word(changed.y, "third"), (1-changed.request) % 256)
                self.assertNotEqual(changed.y[-1].after, 2)
                seen.add(changed.request)
        self.assertEqual(seen, {0, 3})


if __name__ == "__main__":
    unittest.main()
