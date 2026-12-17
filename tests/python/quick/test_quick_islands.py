import unittest

from research.general.orbits.orbits import sample
from research.quick.islands.quick_islands import (IDLE, encode, loader, replay, slot, source, spread,
                           validate)
from research.general.rule30.rule30 import words


class Islands(unittest.TestCase):
    def test_routes(self):
        validate()

    def test_empty_and_live(self):
        self.assertEqual(replay("").reports, ())
        self.assertEqual(replay("01000").reports, ())
        self.assertEqual(replay("001").marks, (2,))

    def test_generated_and_edited(self):
        r = replay("11001100", flip=10, written=True)
        self.assertEqual(r.marks, (10,))
        self.assertEqual(r.reports, (2717,))
        self.assertEqual(r.edited, (3677,))
        s = replay("11001100", flip=11, backend="python")
        self.assertEqual(s.edited, r.edited)

    def test_repeated(self):
        r = replay("110001000100")
        self.assertEqual(r.marks, (14, 18, 22))
        self.assertEqual(len(r.reports), 3)
        self.assertEqual(replay("110001000100", flip=14, written=True).edited, ())

    def test_input_routing(self):
        for w in words(6):
            p = loader(w)
            self.assertEqual(len(p), 3*len(w)+3)
            for i, a in enumerate(w):
                q = loader(w[:i]+str(1-int(a))+w[i+1:])
                self.assertEqual(sum(x != y for x, y in zip(p, q)), 1)

    def test_separated(self):
        boards = []
        for a in range(2):
            for b in range(2):
                x = encode(spread([(a, 0), (b, b)]), check=True)
                self.assertEqual([x[-240*slot(i)-11] for i in range(2)], [a, b])
                boards.append(x)
                t = 240*slot(1)+77
                _, (row,) = sample(x, [(t, 1, 5)])
                self.assertEqual(row == "00001", bool(a and b))
        for k in range(-boards[0].start+1):
            v = tuple(x[-k] for x in boards)
            if k < 16+4290:
                self.assertEqual(v[::2], v[1::2])
            elif k < 240*slot(1):
                self.assertEqual(len(set(v)), 1)
            else:
                self.assertEqual(v[:2], v[2:])

    def test_limits(self):
        self.assertEqual(encode([]).data, encode([IDLE]).data[-26:])
        self.assertEqual(source(""), ())
        with self.assertRaises(ValueError):
            replay("1", flip=0, extra=-1)
        with self.assertRaises(ValueError):
            replay("001", flip=3, written=True)


if __name__ == "__main__":
    unittest.main()
