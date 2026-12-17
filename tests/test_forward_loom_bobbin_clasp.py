from unittest import TestCase

from research.forward_loom_bobbin.clasp.forward_loom_bobbin_clasp import HIGH, PULSE, examples, witnesses
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan, send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive
from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import CORE, encode, step


class TestClasp(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.candidates, cls.sources = witnesses()

    def test_fringes(self):
        self.assertEqual(len(self.sources), 46)
        self.assertEqual(len(self.candidates), 21)
        left = {x for x, y in self.candidates}
        right = {y for x, y in self.candidates}
        self.assertEqual(sorted(map(len, left)), [23, 44, 45])
        self.assertEqual(sorted(map(len, right)), [92, 93, 93, 94, 94, 95, 96])
        self.assertEqual({send(4, x).write for x in left}, {0, 2})
        self.assertEqual({send(4, y).write for y in right}, {2})

    def test_all_four_sweep_witnesses_fail_on_fifth(self):
        for (x, y), w in self.candidates.items():
            q, t = drive(PULSE, w)
            self.assertEqual(q, HIGH)
            self.assertEqual(t, x+w+y)
            phases, _ = drive(PULSE+(4,), w)
            self.assertEqual(phases[:4], HIGH)
            self.assertIn(phases[-1], (0, 3))

    def test_both_outcomes(self):
        table = examples(self.candidates)
        self.assertEqual({k: len(t[1]) for k, t in table.items()}, {0: 1577, 3: 1166})
        for p, (x, w, y) in table.items():
            self.assertEqual(drive(PULSE+(4,), w)[0], HIGH+(p,))
            self.assertEqual(send(4, x+w+y).write, p)

    def test_literal_binary(self):
        for p, (x, w, y) in examples(self.candidates).items():
            t, tape = 0, encode(CORE+w)
            for _ in range(2):
                t, tape = step(t, tape)
            self.assertEqual(scan(t, tape), (4, CORE+w))
            for _ in range(4):
                t, tape = step(t, tape)
            self.assertEqual(scan(t, tape), (4, (4, 2)+CORE+(0,)+x+w+y))
            t, tape = step(t, tape)
            self.assertEqual(scan(t, tape).write, p)
