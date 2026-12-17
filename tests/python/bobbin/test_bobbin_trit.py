import unittest
from itertools import product

from research.bobbin.trit.bobbin_trit import (BLOCKS, X, accepted, advance, alternative, gate,
                         image, intervene, layer, pack, probe, raw, resume,
                         rotate, run_gate, write)


class TritTests(unittest.TestCase):
    def test_normal_form(self):
        for m in range(1, 5):
            for v in product(range(4), repeat=m):
                q = "".join(BLOCKS[j] for j in v)
                for n in range(9):
                    self.assertEqual(image(v, n), q)
                    self.assertEqual(len(image(v, n+3))-len(q), 5*(m-v.count(3)))
                    q = advance(4, q, len(q))

    def test_one_bit(self):
        for v in product(range(4), repeat=3):
            q = image(v, 0)
            for i, bit in enumerate(q):
                if bit == "0":
                    continue
                other = q[:i]+"0"+q[i+1:]
                valid = all(other[j:j+5] in BLOCKS for j in range(0, len(q), 5))
                self.assertEqual(valid, v[i//5] == 2 and i % 5 == 3)
                if valid:
                    a, b = q, other
                    for n in range(12):
                        a, b = advance(4, a, len(a)), advance(4, b, len(b))
                        self.assertEqual(len(a)-len(b), 5*(n//3+1))

    def test_rotate(self):
        for v in product(range(3), repeat=3):
            self.assertEqual(list(rotate(v, 10)), [tuple((d+n) % 3 for d in v)
                                                   for n in range(10)])

    def test_active_erasure(self):
        v = pack((0, 1, 2))
        for n in range(12):
            i = (n+1) % 3
            k = (v[3*i]+n) % 3
            offset = 5*(n+9)*i+probe(n, k)
            t, q = 4, layer(v, n)
            self.assertEqual(q[offset], "1")
            edited = q[:offset]+"0"+q[offset+1:]
            alt = advance(t, edited, len(q))
            j = 5*(n+10)*i+probe(n+1, (k+1) % 3)
            self.assertEqual(write(t+len(q), alt, j)[0], 0)
            self.assertEqual(layer(v, n+1)[j], "1")
            for m in range(12):
                delta = len(layer(v, n+1+m))-len(alt)
                self.assertGreaterEqual(delta, 5*(m//3+1))
                alt = advance(4, alt, len(alt))

    def test_all_eight_choices(self):
        dates = {0: set(), 1: set()}
        for a, b, live in product(range(2), repeat=3):
            w = raw(gate(a, b, live))
            self.assertEqual((len(w), accepted(w), resume(w)[0]), (139, 8418, 7149))
            trace = list(run_gate(a, b, live, 12))
            dates[live].add(tuple(r.output_time for r in trace))
            for i, row in enumerate(trace):
                self.assertEqual(row.result, live and not (a or b))
                self.assertEqual(row.width, 135+(40+5*live)*i)
        self.assertEqual(len(dates[0]), 1)
        self.assertEqual(len(dates[1]), 1)
        self.assertEqual(next(iter(dates[0]))[:3], (7317, 7817, 8437))
        self.assertEqual(next(iter(dates[1]))[:3], (7317, 7827, 8472))

    def test_same_tail(self):
        j, (b, q, after) = alternative(0)
        k, (c, v, enabled) = alternative(1)
        self.assertEqual((j, k, b, c), (7317, 7317, 0, 1))
        self.assertEqual(v, q)
        self.assertEqual((after, enabled), (q, q+X))

    def test_all_replacements(self):
        for a, b, z, t in product(range(2), repeat=4):
            for r in (0, 1, 3, 11):
                self.assertEqual(intervene(a, b, r, z, t), not (z or t))

    def test_feedback_suppressed(self):
        for r in (0, 1, 11):
            trace = list(run_gate(0, 0, 1, r+12, suppress=r))
            self.assertEqual([z.result for z in trace], [1]*r+[0]*12)
            self.assertTrue(all(z.inputs == (0, 0) for z in trace))

    def test_malformed(self):
        with self.assertRaises(ValueError):
            list(run_gate(1, 0, 1, 1, suppress=0))
        with self.assertRaises(ValueError):
            list(rotate((3,), 1))
        with self.assertRaises(ValueError):
            raw(())


if __name__ == "__main__":
    unittest.main()
