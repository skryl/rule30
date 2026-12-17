from itertools import product
from unittest import TestCase

from research.compass.chime.compass_chime import Line, phase
from research.compass.duet.compass_duet import (Window, board, compare, entry, feedback, header, index, program, replay, stage,
                          track, triad, triple, values)
from research.compass.gray.compass_gray import Words, state
from research.compass.tally.compass_tally import Board, evolve


class TestCompassDuet(TestCase):
    def test_headers(self):
        for b in range(2):
            q = Board(0, header(b))
            self.assertEqual(q.P, 2048)
            self.assertEqual(tuple(q.distance(i) for i in range(3)), (14, 17, 18))
            seed = int(q.header[::-1], 2) << 18
            self.assertEqual(evolve(seed, 8192), seed+1)
            self.assertEqual(evolve(seed, 4097) & 1, b)
            self.assertEqual(evolve(seed, 14337), (0x66B0015, 0x64B0015)[b])
            self.assertEqual(evolve(seed, 16384), seed)

    def test_gate_table(self):
        for b in range(2):
            outputs = {}
            for n in (0, 2, 4, 6):
                line = Line(state(n), header(b))
                window = Window(line, 0, board(line))
                s = stage(window)
                self.assertEqual((s.address, s.promote), (0, line.bit(14336, -18)))
                outputs[1-s.latch, s.peer] = s.promote
                line.verify("auto")
            self.assertEqual(outputs, {(x, y): y if b else x ^ y
                                       for x, y in product(range(2), repeat=2)})

    def test_unbounded_input(self):
        for x in (*range(100), 2**120+777, 3**152):
            p = program(x)
            self.assertEqual(entry(p, 2*x) % 8, 6)
            for r in (0, 1, 5, 41):
                a = [entry(p, index(0, p, x, 2*r+j)) for j in range(3)]
                b = [entry(p, index(1, p, x, 4*r+j)) for j in range(5)]
                self.assertEqual(a, [b[0], b[3], b[4]])
                z = x+2*r
                self.assertEqual([values(n) for n in b],
                                 [Words(z, 0), Words(z, 1), Words(z+1, 1),
                                  Words(z+1, 0), Words(z+2, 0)])
                self.assertEqual(phase(a[0]) % 8, 7)

    def test_high_program(self):
        for p in product(range(4), repeat=3):
            for x in range(8):
                base = entry(p, 2*x)
                if base % 8 != 6:
                    continue
                self.assertEqual(index(0, p, x, 0), 2*x)
                self.assertEqual(index(0, p, x, 1), 2*x+3)
                self.assertEqual(index(0, p, x, 2), 2*x+4)
                self.assertEqual(values(base), Words(x, 0))

    def test_synchronized(self):
        _, a = replay(0, steps=2)
        _, b = replay(1, steps=4)
        self.assertEqual([e.path for e, _, _ in a], [(0, 3), (1, 2, 4)])
        self.assertEqual([e.path for e, _, _ in b], [(0,), (3,), (0,), (1, 2, 4)])
        self.assertEqual([e.next_tick for e, _, _ in a], [661504, 3178496])
        self.assertEqual([e.next_tick for e, _, _ in b], [67584, 593920, 661504, 3178496])
        self.assertEqual([v for _, _, v in a], [9, 22])
        self.assertEqual([v for _, _, v in b], [7, 8, 9, 22])

    def test_two_edits(self):
        for mode in range(2):
            _, result = compare(mode)
            self.assertEqual((result.rank, result.initial), (6, 1-mode))
            self.assertEqual((result.gate, result.edited), (1-mode, mode))
            self.assertEqual((result.short, result.edited_short), (bool(mode), not mode))

    def test_bad_arguments(self):
        for call in (lambda: program(-1), lambda: header(2), lambda: index(-1, (), 0, 0),
                     lambda: replay(0, steps=0), lambda: replay(1, x=1, p=())):
            with self.assertRaises(ValueError):
                call()

    def test_six_commands(self):
        _, a = triad(0)
        _, b = triad(1)
        self.assertEqual([v for _, _, v in a], [3, 12, 15, 16, 17, 18])
        self.assertEqual([v for _, _, v in b], [13, 14, 15, 16, 17, 18])
        self.assertEqual([e.next_tick for e, _, _ in a],
                         [67584, 1658880, 1927168, 2977792, 3045376, 3178496])
        self.assertEqual([e.next_tick for e, _, _ in b],
                         [1726464, 1859584, 1927168, 2977792, 3045376, 3178496])
        self.assertEqual([e.path for e, _, _ in a], [(0,), (2, 3), (0, 1), (4,), (0,), (1,)])
        self.assertEqual([e.path for e, _, _ in b], [(0, 2, 3), (1,), (0,), (4,), (0,), (1,)])

    def test_disjoint_residues(self):
        for x in range(48):
            p = program(x)
            for r in (0, 1, 7, 131):
                a = [track(0, p, x, 6*r+j) for j in range(7)]
                b = [track(1, p, x, 6*r+j) for j in range(7)]
                self.assertEqual([v % 8 for v in a], [2, 3, 4, 7, 0, 1, 2])
                self.assertEqual([v % 8 for v in b], [2, 5, 6, 7, 0, 1, 2])
                self.assertEqual(a[3:], b[3:])
                y = x+2*r
                self.assertEqual(triple(a[0]), (y, 1, 1))
                self.assertEqual(triple(a[1]), (y, 0, 1))
                self.assertEqual(triple(b[1]), (y+1, 1, 1))
                self.assertEqual(triple(a[3]), (y+1, 0, 0))
                self.assertEqual(triple(a[6]), (y+2, 1, 1))

    def test_earlier_output(self):
        for mode in range(2):
            _, result = compare(mode, ternary=True)
            self.assertEqual((result.rank, result.initial), (2, 1-mode))
            self.assertEqual((result.gate, result.edited), (mode, 1-mode))
            _, edit, original, changed = feedback(mode)
            self.assertEqual(edit, (118784, 118766))
            self.assertEqual((original.peer, changed.peer), (1, 0))
            self.assertEqual((original.promote, changed.promote), (mode, 1-mode))
