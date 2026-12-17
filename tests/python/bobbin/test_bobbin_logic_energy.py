from itertools import product
import unittest

from research.bobbin.logic_energy.bobbin_logic_energy import (
    POP, PUSH, amplify, digits, erase, frame, mass, normalize, period,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import (
    SOURCE, State, scan, send,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def raw_run(p, w, n):
    """Run literal binary sweeps without access to the frame's schedule."""
    tape = ''.join('0'*d+'1'+'0'*(4-d) for d in w)+'0'*p
    offset = 0
    for _ in range(n):
        tape, offset = (
            ''.join(SOURCE.rules[(offset+i) % 5] for i, b in enumerate(tape) if b == '1'),
            offset+len(tape),
        )
    return scan(offset, tape)


class EnergyTests(unittest.TestCase):
    def test_short_words(self):
        for size in range(5):
            for w in product(range(5), repeat=size):
                m = mass(w)
                k = digits(m)
                children = [send(i, w).ones for i in range(5)]
                self.assertTrue(all(len(u) == m for u in children))
                self.assertEqual(sum(mass(u) for u in children), 5*m)
                for i, u in enumerate(children):
                    self.assertEqual(mass(u)+u.count(3), m+children[i-1].count(3))
                path = erase(w)
                self.assertEqual(drive(path, w)[1], ())
                self.assertLessEqual(len(path), 36*k*m+1)
                if m:
                    path = normalize(w)
                    self.assertEqual(drive(path, w)[1], (4,))
                    self.assertLessEqual(len(path), (36*k+35)*m)
                else:
                    with self.assertRaises(ValueError):
                        normalize(w)

    def test_isolated_run(self):
        for n in range(2, 36):
            w = (4,)*n
            path = POP if n % 5 == 0 else (0, (3-n) % 5)
            child = drive(path, w)[1]
            self.assertEqual(mass(child), 2*(n//5) if n % 5 == 0 else n-1)
        w = (1, 3, 0, 4, 3, 3, 2, 0, 4)
        self.assertEqual(drive(normalize(w)+PUSH*3, w)[1], (4,)*125)

    def test_orbits(self):
        for w in ((0,), (4,), (3, 4), (3, 0, 3, 2, 4), (1,)*5):
            for e in range(1, 4):
                path = period(w, e)
                visited = set()
                s = path
                for _ in range(5**e):
                    self.assertNotIn(s, visited)
                    visited.add(s)
                    s = drive(s, w)[0]
                self.assertEqual(s, path)

    def test_history_counts(self):
        w = (3, 4, 2)
        level = [w]
        alive = 1
        for n in range(7):
            self.assertEqual(sum(map(mass, level)), mass(w)*5**n)
            self.assertEqual(sum(bool(u) for u in level), alive)
            alive = 5*sum(mass(u) > 0 for u in level)
            if n < 6:
                level = [send(i, u).ones for u in level for i in range(5)]
        self.assertLess(alive, 5**7)

    def test_same_frames_on_genuine_binary_sweeps(self):
        for p in range(5):
            for d in range(5):
                parts = [frame(p, w, d, 6) for w in ((0, 1), (3, 4, 3), (4,))]
                for f in parts:
                    self.assertEqual(drive((p,)*6, f.left), (f.history, ()))
                    exits, child = drive(f.history, f.data)
                    self.assertEqual(child, (d,))
                    self.assertEqual(drive(exits, f.right), ((p,)*6, ()))
                    self.assertLessEqual(len(f.left)+len(f.right), 120*3**3)
                a, b, c = [f.word for f in parts]
                self.assertEqual(raw_run(p, a+b*2+c*3, 6), State(p, (d,)*6))
        p = 2
        w = sum((frame(p, (3, 4, 3), d, 5).word for d in range(5)), ())
        self.assertEqual(raw_run(p, w, 5), State(p, tuple(range(5))))

    def test_binary_amplification(self):
        f = amplify(2, (0, 1), 1)
        n = len(f.history)
        self.assertEqual(drive((2,)*n, f.left), (f.history, ()))
        exits, child = drive(f.history, f.data)
        self.assertEqual(child, (4,)*5)
        self.assertEqual(drive(exits, f.right), ((2,)*n, ()))
        self.assertEqual(raw_run(2, f.word*2, n), State(2, (4,)*10))

    def test_padding_and_invalid_arguments(self):
        with self.assertRaises(ValueError):
            frame(0, (4,), 0, 2)
        with self.assertRaises(ValueError):
            frame(0, (4,), 5, 3)
        with self.assertRaises(ValueError):
            period((3,), 2)
        with self.assertRaises(ValueError):
            period((4,), 0)


if __name__ == "__main__":
    unittest.main()
