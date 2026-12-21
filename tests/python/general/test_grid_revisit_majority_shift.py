import os
import unittest

from research.general.grid_revisit import grid_revisit_majority_shift as shift
from research.general.lamp_stop.borrow_script import Op, Sub


def writes(i, radius):
    x = 3 + 4*shift.memory(i, 2*radius)
    digits = []
    for _ in range(radius):
        x = (x ^ ((x << 1) | (x << 2))) >> 2
        digits.extend((str(x & 1), str((x >> 1) & 1)))
    return "".join(digits)


class ShiftTests(unittest.TestCase):
    def test_wiring(self):
        weights = (0, 2, 1)
        b = shift.install(weights, 6, (Op(6, 1),))
        row = b.row(0)
        self.assertEqual(len(row.data), 2238+534*3+1216*3+12+14)
        self.assertEqual(row.start, 1-len(row.data))
        self.assertEqual(b.start, 1543+360*3+768*3)
        for j, p in enumerate(b.pins):
            other = b.row(1 << j)
            self.assertEqual([i+row.start for i, (x, y) in
                              enumerate(zip(row.data, other.data)) if x != y], [p])
            self.assertEqual((row[p], other[p]), (0, 1))
        for n in range(8):
            result = shift.replay(weights, n, 6, (Op(6, 1),))
            self.assertEqual(result.states, "10" if n & 6 else "01")

    def test_two_sweeps(self):
        for i in range(16):
            result = shift.replay((1, 2, 4, 8), i)
            self.assertEqual(result.signal, "10" if i else "11")
            self.assertEqual(result.oscillator[:2], ("01", "11") if i else ("11", "00"))
            self.assertEqual(result.oscillator[2:], (("00", "01") if i else ("01", "00"))*4)
            self.assertEqual(result.states, str(int(i != 0)))
            self.assertEqual(result.writes, writes(i, 8))
            k = (i & -i).bit_length()-1
            self.assertEqual(result.stopped(), None if not i else shift.index(k)//2+1)
            if i:
                self.assertEqual(result.writes.index("0"), shift.index(k))

    def test_arithmetic(self):
        jobs = (Sub("000"), Op(6, 1), Sub("0000"))
        for i in (0, 1):
            for radius in (1, 2, 7, 8):
                x = shift.replay((1,), i, radius, jobs)
                g = i ^ (radius & 1)
                self.assertEqual(x.states, "1100" if g else "0011")
                self.assertEqual(x.answers, ("111", "0000") if g else ("000", "1111"))
        for k in range(16):
            q = k % 2
            for i in (0, 1):
                x = shift.replay((1,), i, 4, (Op(k, q),))
                self.assertEqual(x.states, str(i)+str((k >> (i+2*q)) & 1))

    def test_phase(self):
        for i in (0, 1):
            for flip in range(2, 10):
                x = shift.replay((1,), i, 8, (Op(6, 1),), flip=flip)
                self.assertEqual(x.states[-1], str(i))
        x = shift.replay((1,), 1, repair=True, backend="python")
        self.assertEqual(x.oscillator, ("01", "00")+("01", "00")*4)
        self.assertEqual(x.states, "0")

    @unittest.skipUnless(os.environ.get("RULE30_SHIFT_DOCK") and shift.EXE.is_file(),
                         "set RULE30_SHIFT_DOCK=1 with orbit_fast built for full alarm replays")
    def test_alarm(self):
        for i, edit, answer in ((0, {}, 0), (1, {}, 1), (1, dict(repair=True), 0),
                                (0, dict(flip=4), 1), (1, dict(flip=4), 0)):
            trace = shift.replay((1,), i, alarm=True, scan=True, **edit)
            self.assertEqual(trace.reports, (214659,) if answer else ())
            self.assertEqual(trace.first, 214659 if answer else None)

    def test_domain(self):
        for extra in (dict(flip=1), dict(radius=0), dict(scan=True), dict(flip=2, repair=True)):
            with self.assertRaises(ValueError):
                shift.replay((), 0, **extra)
