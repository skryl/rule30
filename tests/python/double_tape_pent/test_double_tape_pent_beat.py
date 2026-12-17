"""One-column reports, terminal quiet, and a uniform lower-bound witness."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.beat.double_tape_pent_beat import FIRST, SECOND, SITE, alarms, column, control, starts
from research.double_tape_pent.tempo.double_tape_pent_tempo import literals
from research.general.orbits.orbits import EXE, sample


def windows(data, k):
    return {data[i:i+k] for i in range(len(data)-k+1)}


class Local(unittest.TestCase):
    def test_starts(self):
        self.assertEqual(starts(FIRST[:-1]), [])
        self.assertEqual(starts(FIRST+"1"), [0])
        self.assertEqual(starts(FIRST+"1", second=True), [1])

    def test_empty(self):
        for s in range(5):
            row = literals((), (), s).row
            self.assertEqual(alarms(row, 1010), [])
            self.assertEqual(column(row, 0), str(row[SITE]))
            with self.assertRaises(ValueError):
                column(row, -1)


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_positive(self):
        p = literals((1,), (1,), 0)
        self.assertEqual(alarms(p.row, 1259), [])
        self.assertEqual(alarms(p.row, 1260), [1260])
        self.assertEqual(alarms(p.row, p.end+1350), [1260])

    def test_mixed(self):
        bits, mask = (1, 0, 0, 1), (0, 1, 1, 0)
        for s in (0, 2, 4):
            p = literals(bits, mask, s)
            through = p.end+505
            trace = column(p.row, through)
            ticks = [t+1250 for t, e, q in zip(p.starts[:-1], mask, p.labels()[1:], strict=True)
                     if e and q == 0]
            self.assertEqual(starts(trace), ticks)
            self.assertEqual(starts(trace, second=True), [t+1 for t in ticks])
            self.assertEqual(ticks, [t+132 for t, q in p.events() if q == 0])
            probes = list(range(0, through+1, 83))
            measured = sample(p.row, [(t, SITE, 1) for t in probes], "auto")[1]
            self.assertEqual(list(map(int, measured)), [int(trace[t]) for t in probes])

    def test_reference(self):
        ref = control()
        self.assertEqual(ref.starts[4], 25534)
        trace = column(ref.row, ref.end+505)
        self.assertEqual(starts(trace), [])
        self.assertEqual(starts(trace, second=True), [])
        ten = windows(trace[:25534+9], 10)
        eleven = windows(trace[:25534+10], 11)
        for bits, mask, state in [((1,), (1,), 0), ((0, 1), (1, 1), 2),
                                  ((1, 0, 1), (0, 1, 0), 4)]:
            p = literals(bits, mask, state)
            data = column(p.row, p.end+505)
            self.assertLessEqual(windows(data, 10), ten)
            self.assertEqual(windows(data, 11) - eleven, {FIRST, SECOND} if starts(data) else set())
