import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom.spindle.forward_loom_spindle import (ANCHOR, CODE, DELAY, PROGRAM, STRIDE, X, Y,
                                  raw, reference, replay, slots, step)
from research.general.orbits.orbits import EXE


class SpindleTests(unittest.TestCase):
    def test_independent_cells(self):
        for i in range(8):
            bits = format(i, "03b")
            patch = raw(bits)
            self.assertEqual("".join(patch[j-30] for j in (36, 30, 31)), bits)
            for j in range(12):
                if j not in (6, 0, 1):
                    self.assertEqual(patch[j], raw("000")[j])
            self.assertEqual(slots(CODE[i]), bits)

    def test_two_sweeps(self):
        for mode, n in (("pair", 2), ("trio", 3)):
            for i in range(2**n):
                bits = format(i, f"0{n}b")
                for d in (0, 1, 4):
                    count = n*(d+1)
                    q = reference(mode, bits, 2*count, gap=d)
                    self.assertEqual(q.records[count][:n], "".join(str(1-int(b)) for b in bits))
                    self.assertEqual(q.records[-1], q.records[0])
                    self.assertEqual(q.queues[-1], q.queues[0])
                    self.assertFalse(q.alarms)

    def test_programmable(self):
        for i in range(8):
            a, b, c = map(int, format(i, "03b"))
            for action, expected in (("toggle", (a, b, c ^ (a & b))),
                                     ("mix", (b, c, a ^ b)),
                                     ("rotate", (b, c, a))):
                phase = CODE[i]
                for op in PROGRAM[action]:
                    phase = step(op, phase)
                self.assertEqual(tuple(map(int, slots(phase))), expected)

    def test_generated_tail(self):
        for k in (1, 7, 13):
            q = reference("trio", "100", k+3)
            e = reference("trio", "100", k+3, edit=k)
            self.assertEqual(q.records[:k+1], e.records[:k+1])
            self.assertEqual(q.records[k+1:], ("001", "011", "111"))
            self.assertEqual(e.records[k+1:], ("011", "111", "110"))
            self.assertEqual(e.flips, ((DELAY+k*STRIDE, 7),))

    def test_nand(self):
        for i in range(4):
            bits = format(i, "02b")
            q = reference("nand", bits, 33)
            self.assertEqual(q.queues[2], "0"+"".join((Y, X)[int(b)] for b in bits))
            if i == 3:
                self.assertEqual(q.queues[-1], q.queues[0])
                self.assertFalse(q.alarms)
            else:
                self.assertEqual(q.queues[4+i], "000")
                self.assertEqual(q.alarms[0], DELAY+STRIDE*(5+i)+ANCHOR)
                e = reference("nand", bits, 33, edit=4+i)
                self.assertEqual(e.queues[-1], Y+Y+"0")
                self.assertFalse(e.alarms)

    def test_fifo_into_nand(self):
        for d in (0, 3):
            for j in range(8):
                m = (d+1)*j
                for i in range(4):
                    bits = format(i, "02b")
                    q = reference("nand", bits, 10+m, d, j)
                    if m:
                        f = reference("pair", bits, m, d)
                        self.assertEqual(q.records[:m+1], f.records)
                    r = reference("nand", q.records[m][:2], 10)
                    self.assertEqual(q.alarms, tuple(t+m*STRIDE for t in r.alarms))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs native replay")
    def test_native(self):
        for i in range(4):
            bits = format(i, "02b")
            run = replay("nand", bits, 8, right="001")
            self.assertGreater(run.checks, 32768)
            self.assertEqual(run.alarms, (492497, 578506, 664515)[i:])
            if i != 3:
                self.assertFalse(replay("nand", bits, 8, edit=4+i, right="001").alarms)
        self.assertFalse(replay("trio", "100", 4, edit=1).alarms)

    def test_invalid(self):
        for args in (("pair", "000", 3), ("trio", "00", 4), ("trio", "100", 0),
                     ("nand", "0x", 3), ("nand", "01", 4, 1, 2),
                     ("nand", "11", 8, 0, 0, 7), ("trio", "000", 3, 0, 0, 1)):
            with self.assertRaises(ValueError):
                reference(*args)


if __name__ == "__main__":
    unittest.main()
