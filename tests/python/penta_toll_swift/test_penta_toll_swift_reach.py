import unittest
from itertools import product

from research.general.orbits.orbits import sample
from research.penta_toll_swift.reach.penta_toll_swift_reach import board, cycle, replay, witnesses
from research.penta_toll_swift.stream.penta_toll_swift_stream import seed


class ReachTests(unittest.TestCase):
    def test_all_operands(self):
        for q, c, tail in product(range(4), range(2), ("", "1", "0011011110")):
            result = replay(q, c, tail, 33)
            generated = c ^ int(q != 0)
            self.assertEqual(result.generated, generated)
            self.assertEqual(result.countdown, tuple((3-q-i) % 4 for i in range(17)))
            self.assertEqual(result.same_site[0] != result.same_site[1], q < 3)
            beats = tuple(t for t in range(34) if (t+2*q+1) % 8 < 2)
            self.assertEqual(result.reports, () if generated else beats)
            self.assertEqual(result.changed_reports, tuple(t for t in beats if t) if generated else ())

    def test_fixed_alarm_full_cone(self):
        for q, c in product(range(4), range(2)):
            result = replay(q, c)
            requests = [(t, t-2, 3) for t in range(33)]
            actual = sample(result.row, requests, "python")[1]
            changed = sample(result.row, requests, "python", flip=(1, -1))[1]
            self.assertEqual(tuple(i for i, s in enumerate(actual) if s == "000"), result.reports)
            self.assertEqual(tuple(i for i in range(2, 33) if changed[i] == "000"),
                             tuple(i for i in result.changed_reports if i >= 2))
            self.assertEqual(int(actual[1][0]), result.generated)
            for i, action in enumerate((None, (1, -1))):
                val = sample(result.row, [(3, -1, 1)], "python", flip=action)[1][0]
                self.assertEqual(int(val), result.same_site[i])

    def test_twin_rows(self):
        pos = replay(1, 1)
        neg = replay(0, 1)
        self.assertEqual((pos.row.start, pos.row.data), (-3, "1101111"))
        self.assertEqual((neg.row.start, neg.row.data), (-3, "1100111"))
        self.assertEqual(pos.reports[:4], (5, 6, 13, 14))
        self.assertEqual(pos.changed_reports, ())
        self.assertEqual(neg.reports, ())
        self.assertEqual(sample(seed(""), [(3, 0, 7)], "python")[1], [pos.row.data])

    def test_every_deeper_slot(self):
        on, off = board(1, 1), board(0, 1)
        for d in (1, 5, 13):
            natural, generated = witnesses(19, d)
            for start, offsets in ((0, natural), (2, generated)):
                req = []
                for k, m in enumerate(offsets, start):
                    j = d*m-(1 if start else 0)
                    req.append((j+k, j, 1))
                req.sort()
                self.assertEqual(set(sample(on, req, "python")[1]), {"0"})
                if start:
                    self.assertEqual(set(sample(on, req, "python", flip=(1, -1))[1]), {"1"})
                else:
                    self.assertEqual(set(sample(off, req, "python")[1]), {"1"})
        ordinary, changed = witnesses(128, 13, 1000)
        self.assertEqual((len(ordinary), len(changed)), (129, 127))
        self.assertGreaterEqual(min(ordinary+changed), 1000)

    def test_exact_period(self):
        periods = []
        for k in range(21):
            trace = cycle(k)
            periods.append(len(trace))
            self.assertNotIn(trace, (trace*2)[1:-1])
            self.assertEqual(max(map(len, (trace*2).split("1"))), (k+4)//2)
        self.assertEqual(periods[:12], [4, 8, 8, 16, 32, 32]+[64]*6)
        self.assertEqual(periods, sorted(periods))

    def test_invalid(self):
        for action in (lambda: board(4, 0), lambda: board(2, 2), lambda: board(0, 0, "2"),
                       lambda: replay(0, 1, ticks=2), lambda: witnesses(1), lambda: witnesses(3, 4),
                       lambda: witnesses(3, 1, 0), lambda: cycle(-1)):
            with self.assertRaises(ValueError):
                action()


if __name__ == "__main__":
    unittest.main()
