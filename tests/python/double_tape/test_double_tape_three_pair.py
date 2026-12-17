"""Two-predicate table synthesis and physical register programs."""
import itertools
import unittest

from research.double_tape.three.double_tape_three import NEXT
from research.double_tape.three_pair.double_tape_three_pair import (Line, TURN, WORD, clear, command, factor,
                                    install, keys, scan, seven)
from research.general.orbits.orbits import sample
from research.watch_head.fork.watch_head_fork import PRELOAD


def reference(line, x, y, q, rounds):
    path = [q]
    for _ in range(rounds):
        if q == 2:
            break
        flags = [False, False]
        for index in ((1, 0) if line.y_first[q] else (0, 1)):
            if index:
                flags[1] = line.inc_y or y > 0
                y = y+1 if line.inc_y else max(0, y-1)
            else:
                flags[0] = line.inc_x or x > 0
                x = x+1 if line.inc_x else max(0, x-1)
        q = line.exits[4*flags[0]+2*flags[1]+q]
        path.append(q)
    return path


class Paired(unittest.TestCase):
    def test_all_tables(self):
        for target in itertools.product(range(3), repeat=8):
            f, g, h = factor(Line(False, False, (False, True), target))
            for x, y, q in itertools.product(range(2), repeat=3):
                self.assertEqual(h[x][g[y][f[x][q]]], target[4*x+2*y+q])

    def test_all_seven(self):
        for table in itertools.product(range(3), repeat=3):
            word = seven(table)
            self.assertNotIn(1, (word[0], word[-1]))
            self.assertNotIn((1, 1), zip(word, word[1:]))
            for q, target in enumerate(table):
                for k in word:
                    q = NEXT[k][q]
                self.assertEqual(q, target)

    def test_slots(self):
        line = Line(False, False, (True, False), (0, 2, 1, 0, 1, 0, 0, 1))
        x, y = 3, 2
        seq = list(keys([line], x, y))
        self.assertEqual(len(WORD), 427)
        self.assertEqual([i for i, pair in enumerate(zip(seq, seq[1:])) if pair == (1, 1)],
                         [23*i for i in range(7)])
        first = command(line, True, False)
        self.assertEqual(first[9:16], command(line, False, False)[9:16])
        other = command(line, True, True)
        self.assertEqual(first[:9]+first[16:], other[:9]+other[16:])
        with self.assertRaises(ValueError):
            list(keys([], 0, 0))
        with self.assertRaises(ValueError):
            Line(False, True, (False, False), (0, 2))

    @unittest.skipUnless(PRELOAD.is_file(), "long inverse strips use preload_fast")
    def test_first_halt(self):
        line = Line(False, False, (False, True), (0, 2, 1, 0, 1, 0, 0, 1))
        for x, y in ((0, 0), (1, 0), (1, 1)):
            n = max(x, y)+3
            row = install([line], x, y, 1)
            alternate = clear(row)
            self.assertEqual(len(row.data), 16662 + 95243*n)
            self.assertEqual([row.start+i for i, (a, b) in
                              enumerate(zip(row.data, alternate.data)) if a != b], [-2])
            for q, r in enumerate((alternate, row)):
                expected = reference(line, x, y, q, n)
                labels, dates = scan(r, n)
                self.assertEqual(labels[:len(expected)], expected)
                self.assertEqual(dates, [TURN*i for i, v in enumerate(labels) if v == 2])
                if expected[-1] == 2:
                    self.assertEqual(dates[0], (len(expected)-1)*TURN)
                else:
                    self.assertFalse(dates)
            if x == y == 1:
                # Clear the live label at a later boundary and compare the entire suffix.
                _, (w,) = sample(row, [(TURN, -2, 10)])
                self.assertEqual((w[0], w[9]), ("1", "0"))
                _, words = sample(row, [(TURN*i, -2, 10) for i in range(2, n+1)],
                                  flip=(TURN, -2))
                self.assertEqual([v[0] for v in words], ["0"]*(n-1))
