import unittest
from itertools import product

from research.two.duplex import two_duplex as d


def scalar(b, flip=False):
    """Absolute coordinates. Grow the active interval by one each side."""
    live = {i-2*b.ticks for i in range(2*b.ticks+2) if b.bits >> i & 1}
    def digit(j):
        return (j+6 in live)+2*(j+3 in live)
    ax = ay = bx = by = 0
    for t in range(b.ticks+1):
        if t % 8 == 0:
            n = t//8
            if n <= b.k:
                if n:
                    bx += digit(-t)*4**(n-1)
                if n < b.k:
                    ax += digit(-t-16)*4**n
                else:
                    flag = int(-t in live)
                    if flip:
                        live.symmetric_difference_update({-t})
            else:
                m = n-b.k-1
                if not m:
                    report = int(4-t in live)
                    command = int(-t in live)
                if m:
                    by += digit(-t)*4**(m-1)
                if m < b.l:
                    ay += digit(-t-16)*4**m
                else:
                    reject = int(-t in live)
        live = {i for i in range(-2*b.ticks-t-1, t+3)
                if (i-1 in live) != (i in live or i+1 in live)}
    if b.credit:
        ay, by = 4**b.l-1-ay, 4**b.l-1-by
    return d.Result((ax, ay), (0 if flag else bx, 0 if reject else by),
                    flag, report, command, reject)


class Duplex(unittest.TestCase):
    def test_all_transition_tables(self):
        for i, w in enumerate(d.GATES):
            self.assertEqual(tuple(w >> p & 1 for p in (0, 1, 2, 7)),
                             tuple(i >> k & 1 for k in range(4)))
            for b, tail in product(range(2), range(8)):
                r = d.evolve(w | ((b+2+4*tail) << 16), 8)
                self.assertEqual(r & 3, 2+(i >> b & 1))
                self.assertEqual(r >> 4 & 1, i >> (b+2) & 1)

    def test_arbitrary_tape(self):
        for initial in range(2):
            ids = [9, 3, 0, 12, 11, 6, 4, 5, 2, 7, 15, 1, 8, 13, 10, 14]*2
            words = [d.GATES[i] for i in ids]
            row = d.load(words, initial)
            state = initial
            for k, i in enumerate(ids):
                addr = 16*(len(ids)-k-1)
                self.assertEqual(row >> addr & 65535, words[k])
                row = d.evolve(row, 8)
                self.assertEqual(row >> (addr+4) & 1, i >> (2+state) & 1)
                state = i >> state & 1
                self.assertEqual(row >> addr & 3, 2+state)

    def test_all_two_digit_operands(self):
        for x, y, c in product(range(16), range(16), (False, True)):
            b = d.install(x, y, credit=c, k=2, l=3 if c else 2)
            for flip in (False, True):
                v = b.read(flip=flip)
                paid = (x > 0) != flip
                expected = y+(1 if c else -1) if paid else y
                self.assertEqual(v.inputs, (x, y))
                self.assertEqual(v.outputs, (max(0, x-1), max(0, expected)))
                self.assertEqual(v.command, paid)
                self.assertEqual(v.exit, "skip" if not paid else "empty" if expected < 0 else "paid")

    def test_scalar_orbit(self):
        for x, y, c, flip in product((0, 1, 4, 64), (0, 3, 16), (False, True), (False, True)):
            b = d.install(x, y, credit=c)
            self.assertEqual(b.read(flip=flip), scalar(b, flip))

    def test_zero_digit_and_width(self):
        for k, l in ((0, 0), (3, 0), (0, 2)):
            b = d.install(0, 0, k=k, l=l)
            for flip in (False, True):
                self.assertEqual(b.read(flip=flip), scalar(b, flip))
        for args in (dict(k=0), dict(l=0), dict(l=1, credit=True), dict(k=-1)):
            with self.assertRaises(ValueError):
                d.install(1, 3, **args)

    def test_long_carries(self):
        x = 4**41
        y = 4**61-1
        b = d.install(x, y, credit=True)
        self.assertEqual(b.read().outputs, (x-1, y+1))
        self.assertEqual(b.read(flip=True).outputs, (x-1, y))
        c = d.install(4**65, 4**53)
        self.assertEqual(c.read().outputs, (4**65-1, 4**53-1))


if __name__ == "__main__":
    unittest.main()
