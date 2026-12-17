"""Four live writes on a single supplied literal, with five borrow states."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.arithmetic.double_tape_pent_arithmetic import (
    DELAY, INPUT, MASK, OUTPUT, PERIOD, POLARITY, bank, gate, report, trial,
)
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve
from research.two_feedback.five.two_feedback_five import PACKETS

FAST = INVERSE_EXE.is_file() and EXE.is_file()


class Local(unittest.TestCase):
    def test_shielded_gates(self):
        for p in range(3):
            for q, m in enumerate(MASK[p]):
                if p == 0:
                    self.assertEqual(m.bit_count(), q)
                g0, g1 = gate(p, 0), gate(p, 1)
                self.assertEqual([a ^ b for a, b in zip(g0, g1)], [0, 0, 1 << 18, 0, 0])
                for d, sequence in enumerate((g0, g1)):
                    for tail in range(256):
                        z = PACKETS[INPUT[p][q]]+(tail << 8)
                        for j, op in enumerate(sequence):
                            z = (z << 19) | op
                            if j == 2:
                                edge = d
                                pending = 0
                                for i in range(4):
                                    condition = m >> i & 1
                                    pending |= (condition & (1-edge)) << i
                                    edge ^= condition
                                    actual = evolve(z, DELAY[p]+i) >> 18 & 1
                                    self.assertEqual(actual, edge ^ (POLARITY[p] >> i & 1))
                            z = evolve(z, 13)
                        dest = OUTPUT[p][PACKETS.index(z & 255)]
                        self.assertEqual(MASK[min(2, p+1)][dest], pending)

    def test_width(self):
        self.assertEqual([len(bank(x)) for x in (0, 1, 3, 4, 15, 16)], [1, 1, 1, 2, 2, 3])
        self.assertEqual([op.period for op in bank(4, 4)], [PERIOD]*4)
        with self.assertRaises(ValueError):
            bank(4, 1)
        with self.assertRaises(ValueError):
            trial(1, edit=(1, 4))
        with self.assertRaises(ValueError):
            report(())


def expected(x, n, q):
    """Expected signed failure index and the four complete debit words."""
    value = x
    first = 4
    outputs = []
    for i in range(4):
        if MASK[0][q] >> i & 1:
            if not value:
                first = i
            value = (value-1) % (4**n)
        outputs.append(value)
    return first, tuple(outputs)


@unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_reads(self):
        for x, y in ((0, 0), (1, 2), (2, 0), (3, 1), (4, 3), (18, 4)):
            p, run = report((x, y), full=False)
            self.assertEqual(p.hits(), [p.date] if min(x, 4) <= y else [])
            left, right = run.registers
            self.assertEqual(left.after, min(x, 4))
            self.assertEqual(right.before, left.after)
            for r in run.registers:
                self.assertEqual((r.after, r.writes), expected(r.opened, len(r.returns), r.before))

    def test_pin(self):
        p, a = report((1, 1), state=4)
        q, b = report((1, 1), state=0)
        self.assertEqual([p.row.start+i for i, (x, y) in enumerate(
            zip(p.row.data, q.row.data)) if x != y], [-2])
        self.assertEqual(a.registers[1].before, 1)
        self.assertEqual(b.registers[1].before, 4)
        self.assertEqual((p.hits(), q.hits()), ([p.date], []))

    def test_fresh(self):
        values = (3, 2, 1, 0, 4, 1)
        p, run = report(values, full=False)
        q = 4
        for v, r in zip(values, run.registers):
            self.assertEqual((r.opened, r.before), (v, q))
            q, digits = expected(v, len(r.returns), q)
            self.assertEqual((r.after, r.writes), (q, digits))
        self.assertEqual(p.hits(), [p.date] if q == 4 else [])

    def test_all_four(self):
        p, a = trial()
        self.assertEqual((p.date, p.hits()), (45966, [45966]))
        self.assertEqual(a.registers[0].returns, (3, 3))
        self.assertEqual(a.registers[1].writes, (1, 0, 3, 3))
        for bit in (2, 3):
            for write in (1, 2, 3, 4):
                q, b = trial(edit=(bit, write))
                self.assertEqual(p.row, q.row)
                self.assertEqual(q.hits(flip=b.flip), [])
                y = b.registers[1]
                self.assertEqual(y.opened, 2)
                self.assertEqual(y.before, 0 if write == 1 else 1)
                self.assertEqual(y.writes[3], 2 if write == 1 else 1)
                self.assertEqual(y.after, 4)

    def test_persistence(self):
        p, run = trial(3, edit=(2, 4), full=False)
        self.assertEqual(run.registers[0].returns, (3, 1, 1, 1))
        self.assertEqual(p.hits(flip=run.flip), [])


if __name__ == "__main__":
    unittest.main()
