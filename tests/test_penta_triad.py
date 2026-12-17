"""Check instruction boundaries, padded timing and recurring reports."""
import unittest
from itertools import product

from research.penta.counter.penta_counter import TRANSFER, encode, step
from research.penta.triad.penta_triad import base, live, pass_once, tokens, visit


class TriadTest(unittest.TestCase):
    def test_finite_table(self):
        p = (("incX", 0), ("incY", 0), ("decX", 3, 0), ("decY", 2, 4), ("halt",))
        for a in [None, *tokens(p)]:
            low = visit(p, False, a)
            high = visit(p, True, a)
            self.assertNotEqual(low[0], high[0])
            self.assertEqual(len(low[1]), 3)
            self.assertEqual(len(high[1]), 3)

    def test_instructions(self):
        p = (("incX", 0), ("incY", 0), ("decX", 3, 0), ("decY", 2, 4), ("halt",))
        for pc, x, y in product(range(len(p)), range(7), range(7)):
            q, tape = False, base(encode(pc, x, y))
            for _ in range(4 if pc in (2, 3) else 1):
                q, tape, alarms = pass_once(p, q, tape)
                self.assertEqual(len(alarms), len(tape) if pc == 4 else 0)
            self.assertFalse(q)
            self.assertEqual(tape, base(encode(*step(p, pc, x, y))))

    def test_transfer(self):
        for x, y in product(range(6), range(3)):
            q, tape = False, base(encode(0, x, y))
            for j in range(5*x+7):
                q, tape, hits = pass_once(TRANSFER, q, tape)
                self.assertEqual(bool(hits), j >= 5*x+4)
            self.assertEqual(tape, base(encode(2, 0, x+y)))

    def test_delays(self):
        for x in (0, 1):
            q, tape = False, base(encode(0, x, 0))
            rows, alarms = [], []
            for _ in range(6):
                rows.extend(tape)
                q, tape, hits = pass_once(TRANSFER, q, tape, padded=True)
                alarms.extend(len(rows)-len(tape)//3+i for i in hits)
            visits = list(live(TRANSFER, 0, x, 0, len(rows)))
            self.assertEqual([a for a, *_ in visits], rows)
            self.assertEqual([i for i, v in enumerate(visits) if v[-1]], alarms)
            self.assertEqual(bool(alarms), x == 0)
