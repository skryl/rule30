from itertools import product
from unittest import TestCase

from research.compass.tally.compass_tally import Board, decode, depth, evolve, fork, invert, rank, replay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, words


class TestCompassTally(TestCase):
    def test_calibration(self):
        for w in range(1, 12):
            for b in range(1 << w):
                self.assertEqual(invert(w, rank(b) % (1 << w)), b)
                self.assertEqual(rank(b+1)-rank(b), 4*b+7)
                self.assertEqual(depth(rank(b)-1), depth(b))

    def test_inputs(self):
        for data, b in product(words(2), range(4)):
            q = Board(0, data)
            for a in {0, 1, q.cap()}:
                row = q.encode(a, b, "python")
                t = q.P*rank(b)+q.age(a)
                raw = evolve(int(q.header[::-1], 2) << (2*t), t)
                self.assertEqual(row, Row(f"{raw:b}"[::-1], q.distance()-2*t))
                self.assertEqual(row[0], 1-b % 2)
                self.assertEqual(row[2], int(a == 0))
                self.assertEqual(decode(row, 0, len(data), 3), (a, b, data))

    def test_whole_rows(self):
        for data in ("", "1", "01"):
            q = Board(0, data)
            for a, b in product((0, 1), (0, 1, 2)):
                initial = q.encode(a, b)
                new = q.encode(a-1 if a else q.cap(), b if a else b+1)
                dt = 1 if a else q.P*(4*b+7)-q.cap()
                _, (raw,) = sample(initial, [(dt, dt+new.start-1, len(new.data)+2)])
                self.assertEqual(raw, "0"+new.data+"0")

    def test_nested(self):
        q = Board(1, "10")
        _, events = replay(q, 1, 0, 3)
        self.assertEqual([(e.tick, e.level, e.b, e.new) for e in events if e.flag],
                         [(1, 0, 0, 0), (1793, 0, 1, 1), (1794, 1, 0, 0),
                          (4609, 0, 2, 0), (8449, 0, 3, 1),
                          (8450, 1, 1, 1), (8451, 2, 0, 0)])
        self.assertEqual([e.ray for e in events if e.tick == 8440], [0, -1, -3])
        _, rounds = replay(Board(0, "0"), 0, 0, 15, 2)
        self.assertEqual(max(d.level for d in rounds), 4)
        self.assertEqual([e.b for e in rounds if e.level == 1 and e.flag],
                         [i % 4 for i in range(8)])

    def test_marker_removal(self):
        # The only changes to this comparison row are the two ones at the tip.
        for data, b in product(("", "0", "11"), (0, 3, 7)):
            q = Board(0, data)
            a = q.cap()
            row = q.encode(a, b)
            pos = q.distance()-2*q.age(a)-row.start
            self.assertEqual(row.data[pos:pos+2], "11")
            altered = Row(row.data[:pos]+"00"+row.data[pos+2:], row.start)
            checks = []
            for j in range(depth(b)+1):
                delay = q.cap(j)+2-q.age(a)
                checks.append((delay, delay+q.ray(j), 1))
            _, writes = sample(row, checks)
            _, held = sample(altered, checks)
            for j, (w, h) in enumerate(zip(writes, held)):
                self.assertEqual((int(w), int(h)), (1 ^ row[q.ray(j)], row[q.ray(j)]))

    def test_fork(self):
        _, report = fork(Board(1, "10"), 1, 6)
        self.assertEqual((report.edit, report.entry, report.normal, report.edited),
                         ((2, 2), 7928, 12, 10))
        for j, b in enumerate((0, 1, 3)):
            _, report = fork(Board(0), 0, b, j)
            self.assertLessEqual(report.edited, report.normal)
            self.assertEqual((report.normal_xor, report.edited_xor), (0, 1))

    def test_validation(self):
        with self.assertRaises(ValueError):
            Board(-1)
        q = Board(0, "0")
        with self.assertRaises(ValueError):
            q.encode(q.cap()+1, 0)
        with self.assertRaises(ValueError):
            replay(q, 0, 0, 1, 0)
        with self.assertRaises(ValueError):
            fork(q, 0, 1, 0)
        with self.assertRaises(ValueError):
            decode(Row("000"), 0, 0, 1)
