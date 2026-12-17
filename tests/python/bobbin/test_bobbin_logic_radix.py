from itertools import product
from random import Random
import unittest

from research.bobbin.logic_energy.bobbin_logic_energy import mass
from research.bobbin.logic_radix.bobbin_logic_radix import BASES, Register, rank
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import (
    SOURCE, scan, send,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def raw(x, n, sweeps):
    """Apply the literal binary rules, independently of the residue recurrence."""
    tape = ''.join('0'*d+'1'+'0'*(4-d) for d in x.input(n).ones)+'0'*x.write
    offset = 0
    history = [x.write]
    for _ in range(sweeps):
        tape, offset = (
            ''.join(SOURCE.rules[(offset+i) % 5] for i, b in enumerate(tape) if b == '1'),
            offset+len(tape),
        )
        history.append((offset+len(tape)) % 5)
    return tuple(history), scan(offset, tape)


class RadixTests(unittest.TestCase):
    def test_one_sweep(self):
        for w in product(range(5), repeat=3):
            for p in range(5):
                x = Register(p, (4, 3), w, (1, 3, 0))
                for n in range(11):
                    y, m = x.step(n)
                    self.assertEqual(y.input(m), send(*x.input(n)))
                    if x.active:
                        self.assertEqual(m, n//5)
                        self.assertEqual(y.block.count(3), mass(w))
                        self.assertEqual(mass(y.block), 5*mass(w))
                        self.assertEqual(len(y.block), 5*mass(w))
                    else:
                        self.assertEqual(m, n)

    def test_affine_output(self):
        rng = Random(7373)

        def word():
            return tuple(rng.randrange(5) for _ in range(rng.randrange(7)))

        for _ in range(75):
            x = Register(rng.randrange(5), word(), word(), word())
            d = rng.randrange(70)
            t = rng.randrange(7)
            y = x.affine(d, t)
            for m in (0, 1, 3):
                n = d+5**rank(t)*m
                history, state = raw(x, n, t)
                self.assertEqual(state, y.input(m))
                self.assertEqual(history, x.history(n, t))

    def test_signatures(self):
        for w in BASES:
            for j, sig in enumerate(((1, 3), (3, 3), (4, 4), (3, 1), (4, 4))):
                port = (0, 0, j)
                out, child = drive(port, w*25)
                self.assertEqual(out, port)
                self.assertEqual((child.count(3) % 5, mass(child) % 5), sig)

    def test_raw_all_625(self):
        x = Register(0, (), BASES[0], ())
        histories = set()
        for n in range(625):
            h, _ = raw(x, n, 5)
            self.assertEqual(h, x.history(n, 5))
            self.assertEqual(h, x.history(n+625, 5))
            histories.add(h)
        self.assertEqual(len(histories), 625)

    def test_arbitrary_flanks(self):
        for p, w in product(range(5), BASES):
            x = Register(p, (3, 4, 1), w, (2, 0, 4, 3))
            h = [x.history(n, 5) for n in range(625)]
            for t in range(6):
                self.assertEqual(len({s[:t+1] for s in h}), 5**rank(t))
                for n in range(625):
                    self.assertEqual(h[n][:t+1], h[n % 5**rank(t)][:t+1])
            for n in (1, 27, 754):
                self.assertEqual(h[n % 625], raw(x, n, 5)[0])
            self.assertEqual(x.history(10**100+47, 5), h[47])

    def test_silent_and_spent(self):
        x = Register(0, (), (3,), ())
        self.assertNotEqual(x.history(1, 1), x.history(2, 1))
        self.assertEqual(x.history(1, 50), x.history(6, 50))
        self.assertEqual(raw(x, 6, 2)[1].ones, ())
        empty = Register(4, (), (), (3,))
        self.assertEqual(empty.history(0, 20), empty.history(1, 20))

    def test_bad_counts(self):
        x = Register(1, (), BASES[0], ())
        for f in (lambda: rank(-1), lambda: x.input(-1), lambda: x.step(-1),
                  lambda: x.history(-1, 0), lambda: x.affine(-1, 2)):
            with self.assertRaises(ValueError):
                f()
